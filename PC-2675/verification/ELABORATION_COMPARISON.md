# PC-2675 elaboration comparison

The first candidate failed the unchanged checker at PC002675.windingIntegral. Both compiled objects were then imported one at a time with pp.all and pp.proofs enabled. The first attempt to print used an unsupported pp.width option and was corrected; the next read-only print and diff succeeded.

The affected expression is the implicit proof argument to the natural-numeral instance for 2 in the upper endpoint of PC002675.windingIntegral. In the original elaboration the argument is PC002675.unitUniform._proof_2. In the first single-file assembly Lean instead reused PC2675Averaging.uniformReal._proof_2, an otherwise unrelated declaration elaborated before the official definition block. The normed space and integral instances did match. Identical human-readable definitions and ordinary Lean proof checking did not guarantee identical declarations here.

The minimal repair being tested is a source-assembly change only: place the exact original definition block immediately after its original Mathlib import, with no synthetic outer section or preceding proof helpers. The rejected source and original checker are left untouched. The fully expanded raw definition dumps remain private because they contain restricted benchmark material.


## Source repair comparison

The independent source comparison at 07:19:08 UTC verified that the two candidates have the same theorem body and the same helper declarations. Removing the relocated definition block and the assembler's generated section markers makes the sources byte-identical up to blank-line normalization. The new candidate begins with the authorized original prefix, including the import and all setup commands. This is a repair of Lean's accumulation of generated proof references, not a change to the reasoning or theorem.

