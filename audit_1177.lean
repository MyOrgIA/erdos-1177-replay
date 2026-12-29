-- Durable axiom audit for the Erdos1177 bridge (DoD #2).
-- Run via: lake env lean audit_1177.lean
-- Expected for each of the 3 theorems: 'propext', 'Classical.choice', 'Quot.sound'.
-- Any 'sorryAx' line = FAIL (bridge not sorry-free).
import FC1177
import Erdos1177Bridge

#print axioms FC1177.erdos_1177.parts.i
#print axioms FC1177.erdos_1177.parts.ii
#print axioms FC1177.erdos_1177.parts.iii
