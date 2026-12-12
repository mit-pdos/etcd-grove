/- Lean-first (no Rocq counterpart).

**`walLastRead` is the read of the whole history** (I-W; raftcrash's (b), coordinator 2026-12-12): the open WAL's
last read, `walLastRead w = w.contents?.getD walFresh` (`restart/Ops.lean`), is `(walRead Hs).getD walFresh` at the
abstract state `walAbsOfHist md Hs n` of the WAL's history `Hs`, including the empty history. (Stated at
`walReadsOf`'s definition before option (A); re-proved over `walNzH` when (A) is merged.)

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
  rcases List.eq_nil_or_concat Hs with h | ⟨L, o, rfl⟩
  · subst h; rfl
  · show ((Robust.walReadsOf (L.concat o)).getLast?).getD walFresh = _
    rw [List.getLast?_eq_getElem?, Robust.walReadsOf_getElem?]
    simp
    rw [show L.length + 1 = (L ++ [o]).length by simp, List.take_length]
