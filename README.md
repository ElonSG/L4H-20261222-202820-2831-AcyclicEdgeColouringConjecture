# The acyclic edge colouring conjecture

## Original statement

Let $G$ be a finite simple undirected graph of maximum degree $\Delta$. Can its edges always be coloured with at most $\Delta+2$ colours so that distinct edges meeting at a vertex receive different colours and every cycle uses at least three distinct colours?

## Source or original work

Fiamčík posed the higher degree cases in 1978. The journal indexes him as Iosif Fiamčík and the Garden credits Jozef Fiamcik. Alon, Sudakov and Zaks independently posed the general conjecture. The formulation follows the statement contributed by @shc261392 to Open Math Agents.

## Definitions and assumptions

The maximum degree is zero for the empty graph. A cycle is simple, with only its initial and final vertex repeated. The graph need not be connected, and colours may go unused.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Acyclic edge-colouring

https://www.openproblemgarden.org/op/acyclic_edge_coloring

Paper 6b2847bbf485edd10a633b47 / 11 / root

SHA-256: 849f1df49cecc579c62699b1bc68e50d85cf3b27c2af1fc86accd7f2cddb0660

Open Problem Garden 145, Conjecture

Every simple graph with maximum degree $ \Delta $ has a proper $ (\Delta+2) $-edge-colouring so that every cycle contains edges of at least three distinct colours.
