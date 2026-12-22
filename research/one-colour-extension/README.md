# One-new-colour extension criterion and an eight-vertex obstruction

This is partial research on Lean4Human 2831, with original frozen target SHA-256
`e2c01509f4656ec70fdfcc483101da15d2d28ad5241cd34adc9691613f0fb4eb`
and baseline `0a903c188c48911141246916171ed68350486aa2`. The general
acyclic edge-colouring conjecture remains open.

Alon, Sudakov and Zaks, [Acyclic Edge Colorings of Graphs, §2](https://www.math.tau.ac.il/~nogaa/PDFS/asz2.pdf),
start with a proper colouring and independently recolour certain edges with
one fresh colour in their large-girth proof. The following formal criterion
isolates the exact deterministic conditions on such a recolouring.

Fix a proper $k$-colouring $f$. Recolour a selected edge set $M$ with the
new colour $k$, leaving every other colour fixed. The Lean theorem
`AcyclicResearch.extension_iff` says this gives an acyclic proper colouring
exactly when:

- $M$ is a matching;
- every cycle not meeting $M$ originally contains at least three colours;
- every cycle meeting $M$ contains at least two different original colours
  on its unselected edges.

The first requirement is precisely properness after recolouring. In a cycle
meeting $M$, the number of new colours is one plus the number of distinct
original colours on unselected edges. This counts the complete cycle without
any probabilistic argument.

## Obstruction with all eight colours used

On the complete graph of eight vertices, label vertices by the three-bit
integers. Originally colour a nonloop pair $uv$ by $u\mathbin{\mathrm{xor}}v$;
change only the edge $01$ from colour 1 to colour 0. This is proper and uses
every colour 0 through 7, exactly $\Delta+1$ colours.

The intact factors of colours 2 through 7 are six perfect matchings. Any two
of those colours $a,b$ have a bichromatic four-cycle
$0,a,a\mathbin{\mathrm{xor}}b,b,0$. A newly recoloured set preserving
properness has at most four edges, so it cannot meet at least five of the six
intact factors. Two intact colours remain untouched, providing a surviving
bichromatic cycle. Thus no choice of a set to recolour using only a ninth
colour works for this fixed starting colouring.

The theorem `AcyclicResearch.K8.no_one_colour_extension` proves this for
**every** selected subset, including nonmatchings. The additional theorems
`degree_is_seven`, `proper_base`, and `uses_every_base_colour` verify the
degree, properness, and exact use of all eight old colours.

The obstruction only concerns the prescribed initial colouring. The general
conjecture quantifies over arbitrary colourings and remains unsettled here.
A future route must choose a suitable initial colouring jointly with the
set of edges to recolour, or modify old colours too.

## Replay

Use the target's pinned Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` with the corresponding package
oleans already installed. Run from the repository:

```sh
sh research/one-colour-extension/verify.sh
```

If the pinned package cache is stored elsewhere, set `L4H_LEAN_PACKAGES`.
The script checks the manifest package revisions before running Lean on the
exact frozen target and the two research modules in a disposable directory.
The proof output lists the standard three axioms only.

The research contributions are licensed CC BY 4.0. They do not constitute
a submission of Solution.lean.
