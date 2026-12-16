import itertools
import json
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integers(values, size):
    require(type(values) is list and len(values) == size and
            all(type(value) is int for value in values), 'bad integer vector')
    return tuple(values)


def dot(left, right):
    return sum(first * second for first, second in zip(left, right))


def unit(row):
    first, second, third, denom = integers(row, 4)
    require(denom > 0 and first**2 + second**2 + third**2 == denom**2, 'not unit')
    return tuple(Fraction(entry, denom) for entry in row[:3])


def representatives(weights, fees, maps):
    original = sorted(weights)
    indices = list(range(1, len(fees) + 1))
    actions = []
    for raw in maps:
        mapping = integers(raw, len(fees))
        require(sorted(map(abs, mapping)) == indices and
                sorted(map(abs, mapping[:6])) == indices[:6], 'bad permutation')
        action = tuple((abs(value) - 1, 1 if value > 0 else -1) for value in mapping)
        require(tuple(fees[pos] for pos, sign in action) == fees, 'fee mismatch')
        transformed = sorted(tuple(row[pos] * sign for pos, sign in action) for row in weights)
        require(transformed == original, 'not a symmetry')
        actions.append(action[:6])
    prefixes = set()
    for prefix in itertools.product((-1, 0, 1), repeat=6):
        prefixes.add(max(tuple(factor * sign * prefix[pos] for pos, sign in action)
                         for action in actions for factor in (-1, 1)))
    return sorted(prefixes)


def python_search(columns, fees, prefixes, attained):
    size = len(columns)
    tail = [0] * (size + 1)
    radix = 1 << 32
    ones = (radix**len(columns[0]) - 1) // (radix - 1)
    high = ones << 31
    packed = [sum(value << (32 * pos) for pos, value in enumerate(column))
              for column in columns]

    def visit(depth, biased, cost):
        nonlocal best
        negatives = high ^ (biased & high)
        mask = negatives - (negatives >> 31)
        norm = (((biased & (high - ones)) ^ mask) + (negatives >> 31)) % (radix - 1)
        if depth == size:
            best = max(best, norm - cost)
        elif norm - cost + tail[depth] > best:
            visit(depth + 1, biased + packed[depth], cost + fees[depth])
            visit(depth + 1, biased, cost)
            visit(depth + 1, biased - packed[depth], cost + fees[depth])

    for start in range(size - 1, 5, -1):
        best = tail[start + 1]
        visit(start + 1, high + packed[start], fees[start])
        tail[start] = best
    best = attained
    for prefix in prefixes:
        visit(6, high + dot(prefix, packed), dot(map(abs, prefix), fees))
    return tail[6:], best


NATIVE = r'''
#include <algorithm>
#include <cstdlib>
#include <iostream>
using namespace std;
alignas(64) int column[36][2048], partial[37][2048];
int fee[36], tail[37], best, width;

void search(int depth, int cost) {
    int norm = 0;
    for (int pos = 0; pos < width; ++pos) norm += abs(partial[depth][pos]);
    if (norm - cost + tail[depth] <= best) return;
    if (depth == 36) {
        best = norm - cost;
        return;
    }
    for (int choice : {1, 0, -1}) {
        for (int pos = 0; pos < width; ++pos)
            partial[depth + 1][pos] = partial[depth][pos] + choice * column[depth][pos];
        search(depth + 1, cost + abs(choice) * fee[depth]);
    }
}

int main() {
    static_assert(sizeof(int) >= 4);
    int count, attained;
    cin >> width >> count >> attained;
    for (int row = 0; row < 36; ++row) {
        cin >> fee[row];
        for (int pos = 0; pos < width; ++pos) cin >> column[row][pos];
    }
    for (int start = 35; start >= 6; --start) {
        best = tail[start + 1];
        copy_n(column[start], width, partial[start + 1]);
        search(start + 1, fee[start]);
        tail[start] = best;
    }
    best = attained;
    for (int index = 0; index < count; ++index) {
        fill_n(partial[6], width, 0);
        int cost = 0;
        for (int row = 0; row < 6; ++row) {
            int choice;
            cin >> choice;
            cost += abs(choice) * fee[row];
            for (int pos = 0; pos < width; ++pos)
                partial[6][pos] += choice * column[row][pos];
        }
        search(6, cost);
    }
    if (!cin) return 1;
    for (int start = 6; start <= 36; ++start) cout << tail[start] << ' ';
    cout << best << '\n';
}
'''


def maximum(columns, fees, prefixes, attained):
    compiler = shutil.which('c++')
    if '--pure' in sys.argv or not compiler:
        return python_search(columns, fees, prefixes, attained)
    lines = [(len(columns[0]), len(prefixes), attained)]
    lines.extend((fee, *column) for fee, column in zip(fees, columns))
    lines.extend(prefixes)
    payload = ''.join(' '.join(map(str, line)) + '\n' for line in lines)
    with tempfile.TemporaryDirectory() as folder:
        binary = Path(folder) / 'local'
        subprocess.run([compiler, '-std=c++17', '-O3', '-march=native', '-x', 'c++',
                        '-', '-o', binary], text=True, input=NATIVE, check=True)
        output = subprocess.check_output([binary], text=True, input=payload)
    values = list(map(int, output.split()))
    require(len(values) == 32, 'incomplete search')
    tiny, unused = python_search(columns[-13:], fees[-13:], [], 0)
    require(values[-9:-1] == tiny, 'suffix cross-check failed')
    return values[:-1], values[-1]


def main():
    doc = json.loads(Path(__file__).with_name('certificate.json').read_text())
    alice = list(map(unit, doc['alice']))
    bob = list(map(unit, doc['bob']))
    weights = [integers(row, 36) for row in doc['weights']]
    fees = integers(doc['fees'], 36)
    require(len(alice) == 36 and 0 < len(weights) == len(bob) <= 2048, 'dimensions')
    require(min(fees) >= 0 and sum(fees) < 10**9 and
            sum(sum(map(abs, row)) for row in weights) < 10**9, 'unsafe range')
    witness = integers(doc['witness'], 36)
    require(max(map(abs, witness)) <= 1, 'not ternary')
    attained = sum(abs(dot(row, witness)) for row in weights) - dot(fees, map(abs, witness))
    prefixes = representatives(weights, fees, doc['symmetries'])
    print('settings:', len(alice), len(bob), 'prefix representatives:', len(prefixes), flush=True)
    scale = 10**15
    lower = -scale * sum(fees)
    for row, axis in zip(weights, bob):
        lower += (scale * sum(weight * dot(axis, point) for weight, point in zip(row, alice))) // 1
    require(lower > 0, 'nonpositive quantum slope')
    tail, bound = maximum(list(zip(*weights)), fees, prefixes, attained)
    require(bound == attained, 'witness is not optimal')
    print('suffix maxima:', *tail)
    print('local maximum:', bound, 'quantum slope at least:', lower, '/', scale)
    upper = bound * scale * 10**12 // lower + 1
    require(upper <= 623800000000, 'bound not reproduced')
    command = 'python3 -B verify.py' + (' --pure' if '--pure' in sys.argv else '')
    print(json.dumps(dict(valid=True, independent=True, problem_id='PC-852', command=command,
                          one_sided_strict_upper='0.%012d' % upper, local_maximum=bound)))


if __name__ == '__main__':
    main()
