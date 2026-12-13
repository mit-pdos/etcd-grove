# X04 composition check

The library module `skel/RealRowsLinked.lean` proves the assembly from explicit component laws on robust-int `1c711484e94`. It changes no existing definition. The member uses the real cluster image and the directory's own provenance. The equality used in the snapshot directory compares only the two `dataOf` projections. File identity and the network image still require their physical certificates. The WAL incarnation is existential in `codeW`. The consumer must recover its tie to the opening pin.

[RealCheck.lean](RealCheck.lean) is a standalone diagnostic for [#92](https://github.com/mit-pdos/etcd-grove/issues/92#issuecomment-7658242303). It deliberately contains named holes: 14 at robust-int `e8dee99bdec`, 12 on `z4-t1-x04` (W18 and D19 filled from T2's `skel/ImgRCode.lean`). The live table, with each hole's producer and status, is zeldovich-4 T1's `HOLES.md`. Do not import it or treat its result as a proof. From a configured build worktree, use the team's VM wrapper for both commands.

```sh
lake build Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
lake env lean notes/x04/RealCheck.lean
```

The final check compares the complete type to theorem A after removing only the realization, its hypotheses and canonical Serve. It rejects a conclusion depending on one of those binders. Passing this check does not establish that the pending laws are satisfiable.

| Holes | Inventory | Work still needed |
|---|---|---|
| 2 definitions (W18, D19 filled) | W24, W27 | WAL lower bound and concrete restart seams |
| 4 image obligations | W28/D27, D28, D29, W33 | Both rest transfers, data open and WAL open |
| 1 fresh obligation | W41/D39/D40 | Allocation. The integrated type lacks the fresh-state restriction |
| 4 constructor and Start obligations | W07, W06, W02, W09/W10 | Link the restart core, connect the image walk, close the fresh walk and run the common Start |
| 1 serving obligation | X03 | Canonical Serve in every generation |

The integrated interface still uses the old restart and fresh resources. The assembly isolates the places to recheck after changes on the other branches. In particular, keep the surviving WAL index in the next data representation. A generic `RemoveAll` lemma cannot be assumed to close W02. The diagnostic passes the conditional W49 proof and the linked D53/D54 proofs into that obligation.
