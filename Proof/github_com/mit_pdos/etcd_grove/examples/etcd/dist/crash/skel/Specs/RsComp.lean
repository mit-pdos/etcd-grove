/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): the component invariants and the operations' atomic-update shapes on the
restart, live-install and run paths** (design §2-§3). Everything is over the pure interface `RsK1` (`RsK1.lean`).
The code-level representations are parameters. What a Go function must provide is the K3 obligation listed in
`skel-restart-handoff.md`.

Shapes (sent to the hSC lead 2026-12-11; S2 per the lead's decision, amended by findings S2-a/S2-b):
- `walAbs γw q w`: the WAL's abstract state (I-W). From `Open`'s return (restart) or `Create`'s (first start) the
  live representation, raft's `rnDurInvK`, holds it whole (`walLiveInv`).
- `dataAbs γd q d`: the data directory's abstract state (I-B, I-S). Split ½ to the data store (`dataStoreInv`) and
  ½ to the member invariant once the boot ends (S2-b: code's ¼ is deposited there, so that rafthttp's
  `SaveDBFrom` and the apply thread can both be served).
- `snapAvailR γa j`: a persistent receipt that snapshot `j` is available (I-S, design §3's `snapAvail`), whose
  authority the member invariant holds.
- `memberInvB`: the member invariant at a born member (restart and run). It holds `dataAbs ½` and the receipts'
  authority with the pure `DataOk d ∧ ∀ receipted j, SnapAvail d j`, or the crash's token.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.RsK1
public import Proof.os.SharedAuX
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.GhostMap
public import Perennial.Ghost.Token

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Skel

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs Perennial.EtcdGrove.Robust

/-- (I-W) `WalAbs` is countable (a ghost variable's value). This is the same encoding as `robust/WalStore.lean`'s
`walAbs_countable`, restated so as not to import that overlay file. K1 should own the one instance: the boot
helper's `walAbs` must use the same instance, or the two `ghostVar`s differ. -/
instance skelWalAbs_countable [GooseExts] : Pos.Countable WalAbs :=
  .ofInjective (fun
      | .none => Pos.Countable.encode ((0 : Nat), ([] : List w8), ([] : List StorContents), (0 : Nat))
      | .made md H m => Pos.Countable.encode ((1 : Nat), md, H, m))
    (by
      rintro (_ | ⟨_, _, _⟩) (_ | ⟨_, _, _⟩) h <;> have h := Pos.encode_inj h <;> simp_all)

section comp
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable (K : RsK1) [hK : Pos.Countable K.Dat]

/-- **The WAL's abstract state** (I-W, design §3): fraction `q` of ghost variable `γw` at `w`. -/
def walAbs (γw : GName) (q : Qp) (w : WalAbs) : IProp GF := ghostVar γw q w

/-- **The data directory's abstract state** (I-B/I-S, design §1; S2: `db`/`pend` frozen at a backend open,
`K.frozenDb`; `snaps` tracked). -/
def dataAbs (γd : GName) (q : Qp) (d : K.Dat) : IProp GF := ghostVar γd q d

/-- **A snapshot-availability receipt** (I-S, design §3's `snapAvail γd j`; persistent): index `j` is in the member
invariant's set of available snapshots, so `SnapAvail d j` holds of the data directory's state from now on. The
WAL's live representation takes one for every snapshot record it writes (`SaveSnap`): rafthttp's `SaveDBFrom`
mints it for a received snapshot (`snapshotter.SaveDBFrom` before `raft.Step`); the apply thread's own snapshot
mints it at its applied index, which the backend reached. -/
def snapAvailR (γa : GName) (j : Nat) : IProp GF := ghostMapElem γa j DFrac.discard ()

instance snapAvailR_persistent (γa : GName) (j : Nat) : Persistent (snapAvailR (GF := GF) γa j) := by
  unfold snapAvailR; infer_instance

/-- **The born member's pure coupling** (I-B + I-S): every durable backend is an image, and every receipted index
is available. -/
def RsK1.MOk (d : K.Dat) (A : GMap Nat Unit) : Prop :=
  K.DataOk d ∧ ∀ j, A.lookup j = some () → K.SnapAvail d j

/-- The born member invariant's namespace. -/
abbrev memberBN : Namespace := nroot .@ "etcdSkelMemberB"

/-- **The born member's invariant body** (I-B, I-S): the data directory's half (S2-b: the boot's ¼ deposited) and
the receipts' authority, at a coupling `MOk`. -/
def memberBodyB (γd γa : GName) : IProp GF :=
  iprop(∃ (d : K.Dat) (A : GMap Nat Unit), dataAbs K γd (1 : Qp).half d ∗ ghostMapAuth γa 1 A ∗ ⌜K.MOk d A⌝)

instance dataAbs_timeless (γd : GName) (q : Qp) (d : K.Dat) : Timeless (dataAbs (GF := GF) K γd q d) := by
  unfold dataAbs; infer_instance

instance memberBodyB_timeless (γd γa : GName) : Timeless (memberBodyB (GF := GF) K γd γa) := by
  unfold memberBodyB; infer_instance

/-- **The member invariant at a born member** (design §2, I-B/I-S): its body, or the crash's token `γt`. -/
def memberInvB (γd γa γt : GName) : IProp GF :=
  inv memberBN iprop(memberBodyB K γd γa ∨ crashed ∗ token (GF := GF) γt)

instance memberInvB_persistent (γd γa γt : GName) : Persistent (memberInvB (L := L) K γd γa γt) := by
  unfold memberInvB; infer_instance

/-- **The WAL's live representation** (I-R/I-W, design §3: raft's `rnDurInvK` extended with `walAbs`'s authority,
allocated at `Open`'s return on a restart). `RepL w` is the code-level part, a K3 parameter: the open handle's
history and synced lower bound; `raftState` at a state `StorageHoldsHF` ties to `w`'s contents (`rnDurBodyK`); and a
receipt `snapAvailR γa` for every snapshot index a written prefix names. -/
def walLiveInv (Nw : Namespace) (γw : GName) (RepL : WalAbs → IProp GF) (tok : IProp GF) : IProp GF :=
  inv Nw iprop((∃ w : WalAbs, walAbs γw 1 w ∗ RepL w) ∨ crashed ∗ tok)

instance walLiveInv_persistent (Nw : Namespace) (γw : GName) (RepL : WalAbs → IProp GF) (tok : IProp GF) :
    Persistent (walLiveInv (L := L) Nw γw RepL tok) := by
  unfold walLiveInv; infer_instance

/-- **The data store** (I-B/I-L, design §2-§3): `dataAbs`'s other half with the code-level representation `RepD d`
(the open backend's payload under S2: the current durable data, its I-L batch-lock invariant; the snapshot
directory's files). The parameter is K3's. -/
def dataStoreInv (Nd : Namespace) (γd : GName) (RepD : K.Dat → IProp GF) (tok : IProp GF) : IProp GF :=
  inv Nd iprop((∃ d : K.Dat, dataAbs K γd (1 : Qp).half d ∗ RepD d) ∨ crashed ∗ tok)

instance dataStoreInv_persistent (Nd : Namespace) (γd : GName) (RepD : K.Dat → IProp GF) (tok : IProp GF) :
    Persistent (dataStoreInv (L := L) K Nd γd RepD tok) := by
  unfold dataStoreInv; infer_instance

/-! ## The operations' atomic-update shapes

A data operation is a step `f` of the data directory's abstract state at a precondition `pre` that the store knows
(its payload). It asks its client for an `osAUncX` over `dataAbs ½`, the store holding the other half. The commit
tells the client `pre d`. -/

/-- The client's update a data step asks for (`osAUncX`: opened with the generation's `notCrashed`). -/
def dataStepAU (γd : GName) (f : K.Dat → K.Dat) (pre : K.Dat → Prop) (Q : K.Dat → Unit → IProp GF)
    (M : CoPset) : IProp GF :=
  osAUncX (L := L) (fun d => dataAbs K γd (1 : Qp).half d)
    (fun d (_ : Unit) => iprop(⌜pre d⌝ ∗ dataAbs K γd (1 : Qp).half (f d))) Q M

/-- **A data operation's spec shape, at the ghost level** (the `.spec` hypotheses of `RestartOps.lean` instantiate
it). The operation, from the store with its code-level precondition `P` and the client's update for step `f` at
`pre`, at a step where the generation has not crashed (`notCrashed`, returned), commits the client's update. K3
states it as the Go call's triple, with the call's `WP` in place of the fancy update. -/
abbrev dataOp.spec (Nd : Namespace) (γd : GName) (RepD : K.Dat → IProp GF) (tok : IProp GF)
    (f : K.Dat → K.Dat) (pre : K.Dat → Prop) (P : IProp GF) : Prop :=
  ∀ (Q : K.Dat → Unit → IProp GF) (M : CoPset), (↑Nd : CoPset) ⊆ M →
    ⊢ dataStoreInv (L := L) K Nd γd RepD tok -∗ P -∗ notCrashed (GF := GF) -∗
      dataStepAU (L := L) K γd f pre Q (M \ ↑Nd) -∗ |={M}=> notCrashed (GF := GF) ∗ ∃ d, Q d ()

end comp

end Skel
end EtcdGrove
end Perennial
