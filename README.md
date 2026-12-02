# A matching obstruction to Hamiltonicity resilience in minimum-degree-three graphs

**Author:** Yitzchak Shmalo (Einstein Institute of Mathematics and the Rachel and Selim Benin School of Computer Science and Engineering, The Hebrew University of Jerusalem)

## Summary
Let $G$ be drawn uniformly from the set $\mathcal{G}^{\ge 3}_{n, m}$ of simple labelled graphs on $n$ vertices with $m = \lfloor c n \rfloor$ edges and minimum degree at least $3$, where $c > 3/2$ is fixed (or $c = 3/2$ along even $n$). We prove that with high probability $G$ contains a three-edge matching $M$ such that $\delta(G - M) \ge 2$ while $G - M$ has no spanning $2$-factor (hence no Hamilton cycle). Consequently, whenever $G$ is Hamiltonian with high probability, its uniform integer local Hamiltonicity resilience equals $0$ with high probability.

## Repository Contents
- `main.tex` / `main.pdf` — Complete manuscript with self-contained proofs, vector figures, symbol table, and provenance-backed AI disclosure.
- `figures/` — Vector PDF figures (`fig1_clean_center_gadget.pdf`, `fig2_truncated_poisson_density.pdf`, `fig3_finite_checks_and_audit.pdf`).
- `explore.py` — Exact small-graph resilience enumerations ($n \in \{4, 5, 6\}$), $10$-vertex witness checks, and exact stub-pairing checks.
- `audit.py` — Independent blossom incidence-gadget $2$-factor verification and exact weight-cancellation checks.
- `independent_audit.py` — Independent binary edge-constraint $2$-factor solver (33856 graphs), 75-digit parameter checks, and exact-law conditioned sampling.

## Reproducibility
```bash
python explore.py
python audit.py
python independent_audit.py
pdflatex main.tex && pdflatex main.tex
```
