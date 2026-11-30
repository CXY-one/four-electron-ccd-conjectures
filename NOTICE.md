# Attribution and licensing

This repository's original code, proofs and documentation are released under the MIT License. Third-party materials retain the licensing terms of their source. The conjecture statements in `docs/SOURCE_AUDIT.md` are quotations from Faulstich, Galgano, Neuhaus and Portakal, *On the Coupled Cluster Doubles Truncation Variety of Four Electrons*, arXiv:2602.16580v2, CC BY 4.0. The Markdown transcription changes typography and layout.

`n12/nilpotent/nilpotent_normal_forms.json` records the numerical exterior-basis representatives and orbit identifiers in Table 10 of Antonyan / Oeding, *A translation of “Classification of four-vectors of an eight-dimensional space”, by Antonyan, L. V., with an appendix by the translator*, arXiv:2205.09741v3. The matrix calculations, certificates and proofs in this repository are separately generated. Seven-dimensional normal forms in `track_b/flattenings.py` are credited to D. Ž. Djoković's Table I. Complete citation details and original author code archives are linked in `docs/REFERENCES.md`.

Julia and Python package manifests list external dependencies. Lean and mathlib are obtained as external dependencies. Their distributions retain their respective licenses.

## AI assistance

This project was carried out through an AI-driven research workflow with the following division of roles:

- **GPT-6.2 Astra** (via OpenAI Codex) carried out the mathematical derivations, algebraic-geometry proofs, orbit/Cartan enumerations, Python/Julia certificate generation, Lean 4 formalization, and technical drafting.
- **Gemini 4 Neon** handled problem selection and scoping, literature verification, independent mathematical/Lean auditing, and README/documentation editing.
- **The human contributor** (`CAOXIANYUE2020@gmail.com`) conceived the initial research idea, provided API tokens and compute, and coordinated the workflow across agents.

The cited researchers supplied the prior conjectures, theories, and orbit tables. The repository explicitly distinguishes machine-checked finite certificates from the geometric steps justified in writing. No independent human peer review is claimed.
