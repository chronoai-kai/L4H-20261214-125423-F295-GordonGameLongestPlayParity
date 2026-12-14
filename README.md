# Parity of the winner on longest Gordon plays

## Original statement

For a finite group, a longest legal play exists. White wins every longest play exactly when its length is odd. If a full directed terrace exists, all longest plays have length one less than the group order, and White wins them exactly when the order is even.

## Source or original work

Tong Niu, study of the Gordon game on small finite groups, first arXiv edition, December 2026.

## Definitions and assumptions

Use the finite group with the stated order or multiplication. In the Gordon game White starts at the identity. Both the new position and the step must be unused. A player who cannot move loses.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

The Gordon game of a group of order at most 22: a complete table, two corrections, and the parity of the prolonger

https://arxiv.org/pdf/2612.15582v1

File SHA-256: 9bc01f4927c806679bb43da05166f4f9cf00b1bb3cdee04afdd92dcc0e41fc6f

Page 2, Proposition 1, with proof in Section 2

Some play has length L(G) and none is longer. The player who cannot move at the end of such a play loses; that player makes move L(G)+1 and is White iff L(G)+1 is odd iff L(G) is even. So the winner of a maximal-length play is White iff L(G) is odd. If G is sequenceable, a directed terrace is a play of length n-1 and no play is longer, so L(G)=n-1; this is odd iff n is even.
