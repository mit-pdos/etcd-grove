/- Lean-first (no Rocq counterpart).

**The one `Pos.Countable` instance of the real WAL abstract state** (skeleton K1, d4 hSC, 2026-12-11): `R/Abs.lean`'s
`WalAbs` (I-W: the WAL directory's abstract state, `wal.go:102-283`), for its ghost variable. The encoding K2-boot
(`skel/MemberU.lean`) and K2-restart (`skel/Specs/RsComp.lean`) each wrote, now owned here once so that both
`walAbs` ghost variables use the same instance. Not part of the pure model (`Model/Base.lean`'s `WalAbsG` is the
abstract `WalAbs`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.Abs
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.Skel.Model

open Perennial.EtcdGrove.Robust go_etcd_io.raft.v3

/-- I-W: `WalAbs` is countable (a ghost variable's value). -/
instance walAbs_countable [GooseExts] : Pos.Countable WalAbs :=
  .ofInjective (fun
      | .none => Pos.Countable.encode ((0 : Nat), ([] : List w8), ([] : List StorContents), (0 : Nat))
      | .made md H m => Pos.Countable.encode ((1 : Nat), md, H, m))
    (by
      rintro (_ | ⟨_, _, _⟩) (_ | ⟨_, _, _⟩) h <;> have h := Pos.encode_inj h <;> simp_all)

end Perennial.EtcdGrove.Skel.Model
