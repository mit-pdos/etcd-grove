/- Lean-first (no Rocq counterpart).

**`walLastRead` is the read of the whole history** (I-W; raftcrash's (b), coordinator 2026-12-12): the open WAL's
last read, `walLastRead w = w.contents?.getD walFresh` (`restart/Ops.lean`), is `(walRead Hs).getD walFresh` at the
abstract state `walAbsOfHist md Hs n` of the WAL's history `Hs`, including the empty history. (Re-proved over option (A)'s
`walNz` after merging raftcrash-real `8d656e0d5b`: a history that wrote no record reads `walFresh`.)

Defs tier: a lemma. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

theorem walLastRead_ofHist [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    (md : Robust.WalMeta) (Hs : WalHist) (n : Nat) :
    walLastRead (Robust.walAbsOfHist md Hs n) = (walRead Hs).getD walFresh := by
  unfold walLastRead Robust.walAbsOfHist Robust.WalAbs.contents?
  show ((Robust.walReadsOf Hs).getLast?).getD walFresh = _
  by_cases hz : Robust.walNz Hs = []
  · have h0 : Robust.walReadsOf Hs = [] := by
      unfold Robust.walReadsOf; rw [hz]; rfl
    rw [h0, ← Robust.walRead_walNz, hz, Robust.walRead_nil_fresh]
    rfl
  · have hpos : 0 < (Robust.walNz Hs).length := List.length_pos_iff.mpr hz
    unfold Robust.walReadsOf
    rw [List.getLast?_eq_getElem?, Robust.walReadsOfOps_length, Robust.walReadsOfOps_getElem?, if_pos (by omega),
      Nat.sub_add_cancel hpos, List.take_length, Robust.walRead_walNz]
    rfl
