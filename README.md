# Rubik's Cube solver

Entry for make.fun's "Build the best Rubik's Cube solver" bounty. `node main.ts` reads `/input/<id>/cube.txt`
(Kociemba facelet string) and writes `/output/<id>/solution.txt`.

Kociemba's two-phase algorithm, searched over six views of each cube (three axes, and the inverse cube), keeping
the shortest solution found. Phase-1 pruning uses twist x slice, flip x slice and twist x flip tables; phase 2 uses
corner-perm x slice-perm and edge-perm x slice-perm tables. The search stops after a fixed node budget, so two runs
write the same bytes. Practice set: 727,974 in about 17 s.
