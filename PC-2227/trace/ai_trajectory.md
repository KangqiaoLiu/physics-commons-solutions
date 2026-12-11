# Redacted AI-assisted research record

This is a chronological summary of supplied research records and the conversation, not a verbatim transcript or an export of raw model tool calls. The human contributor directed the research, reviewed handoffs, and selected the final scope. The records below describe contributions actually reported in the exchanged materials. Private conversations, paths, identifiers and restricted task files are omitted.

## 2026-12-10 to 2026-12-11: initial work (BoBo)

BoBo selected PC-2227, designed an orbital-product quench and constructed a local conserved charge selecting one particle per momentum. An initial linear dispersion with an arithmetic relation was replaced by one with separate transcendental coefficients. Cyclotomic irreducibility at odd-prime sizes gave uniform weights on distinct energies. The first construction used an extensive window, later narrowed to width proportional to size to the power 2/3. Exact occupation counting and real-space spin calculations were used for finite checks. BoBo also derived the Ising shell dimension, retained weight, atypical fraction and the Berry–Esseen polynomial lower bound. The initial autonomous run's exact model/effort is not exposed in the supplied record.

## 2026-12-11: collaborative extensions

- Two GPT-6.2 Sol workers (high effort, as reported by BoBo) independently reviewed the initial construction and strengthened Ising energy concentration. A GPT-6.2 Astra Max worker derived the strong-field commutator reduction and the Dicke leakage identity; a Sol worker examined possible counterexamples. The exponential Ising participation bound remained unresolved.
- A ChatGPT GPT-6.2 Thinking thread derived an extension to the full half-filled zero-momentum sector, removing the additional conserved-charge restriction and proving a strict exponent comparison.
- BoBo independently reproduced the extension and generalized the linear-dispersion result to classes of even and composite lengths using cyclotomic rank and collision estimates. Astra Max derived the positive effective-dimension exponent for the rotation-averaged XX model along odd primes and identified the obstruction to carrying the proof back to the exact Ising model. BoBo independently verified the pair law at finite sizes.
- The ChatGPT thread proposed a fixed noncommuting onsite orbital field, producing a square-root dispersion. It proved rational independence of the positive branch at all integer lengths via distinct algebraic shifts and transcendence, retained equal band weights with a perpendicular orbital preparation, and derived shell counting, eigenbasis-independent rarity estimates, and explicit atypical eigenvectors. The analytic proof and finite diagnostics were exchanged with BoBo.
- BoBo reported that the all-length proof had no identified flaw and that the diagnostics were reproduced. The human contributor agreed to use this theorem as the principal result and to submit a partial result for PC-2227.

## Final preparation

The ChatGPT thread reread the exchanged archive, made the main proof self-contained by incorporating the spin locality and translation arguments, checked the directly related literature (including Riddell and Bertini), and reran nine supplied verification programs successfully. The five programs directly supporting the final theorem and Ising supplements, and their fresh stdout logs, are included. Earlier versions are superseded by the main theorem and retained privately in the original cumulative archive. No official checker was run; no official Ising solution is claimed. The independent review report above is a report from BoBo, not a human expert review or official certification.
