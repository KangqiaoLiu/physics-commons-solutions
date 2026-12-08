"""Plot the proved global bound and the exact local factor for one qubit."""
from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np
from verify import constants, global_bound, local_factors


def main():
    gamma, kappa, gain = 1.0, 0.025, 0.8
    _, lam, _ = constants(gamma, kappa, gain)
    periods = np.linspace(0.002, 4, 400)
    global_values = global_bound(periods, gamma, kappa, gain)
    local_values = np.array([max(local_factors(t, gamma, kappa, gain))
                             for t in periods])
    fig, ax = plt.subplots(figsize=(7, 4.3), constrained_layout=True)
    ax.plot(periods, global_values, label='Global upper bound, Eq. (11)')
    ax.plot(periods, local_values, label='Exact local factor, Eq. (16)')
    ax.plot(periods, np.exp(-lam * periods), linestyle=':',
            label='Nominal continuous-time bound')
    ax.axhline(1, linestyle='--', linewidth=1, label='Unit contraction factor')
    ax.set(xlabel=r'Sampling period $\Delta$', ylabel='One-step factor',
           xlim=(0, 4), ylim=(0, 3.7),
           title=r'$\gamma=1,\ \kappa=0.025,\ g=0.8$')
    ax.legend(loc='upper left', frameon=False, fontsize=9)
    fig.savefig(Path(__file__).with_name('contraction.png'), dpi=250)
    plt.close(fig)


if __name__ == '__main__':
    main()
