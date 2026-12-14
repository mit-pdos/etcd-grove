/- Lean-first (no Rocq counterpart).

**I-L finding 3, option A: a commit that reads the apply protocol's link at its commit point** (lead 1's finding 3;
lead 3, 2026-12-12). `commit_save_auR` (`InvApply.lean`) runs its continuation after the invariant closes, with the
image row and `commitOk` only: the link (`consLk γ Lk s`, the counter's half in I-L's `ilLk`) is not seen, so the
batch lock's commit cannot put its stored index's prefix against the lock side's `srvPr` (`il_commit` needs both
halves). `commit_save_auL` is `commit_save_auR` with one more argument, a wand on the link at the state the commit
persists (`commitLkW`: nothing in flight, `commitOk s m`), applied before the invariant closes in the current and
frozen cases, whose result `R m` the continuation gets; in the retired case (an old backend's `Close`) the wand comes
back unapplied. `il_commitW` builds the wand at I-L's link from the lock side's `srvPr` (`il_commit` in the link's
live part; the counter at `0` in its boot part).

A side module (defs tier, imported by nothing): `InvApply.lean` is imported by 3281 modules; once approved
(ledger, I-L finding 3) the variant moves beside `commit_save_auR`. Each definition's invariant: **I-L**. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ILAgree
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CommitSaveAuL

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {Rw : TRow GF}

/-- (I-L) **I-L's certificate at a commit storing `m`**: the lock side's `srvPr` back, and either the committed prefix
`B` ending at `m` with the view as its `restImg`, from the link's live part (`il_commit`), or, in the link's boot part
(the counter at the backend's opened stored index `n0`), the view as `restImg` of the committed prefix of length `n0`,
stored at `n0` (`uint.nat m = n0`: the boot part pins `p` to the opened index, `consLk`). -/
def ilCommitR (γr : ReadNames) (k0 : Nat) (γls : GName) (n0 : Nat) (v : GMap GoString backend.BktData) (m : w64) :
    IProp GF :=
  iprop(srvPr γr k0 γls v ∗
    ((∃ B : List EntryModel, srvRLogLb γr.raft B ∗
        ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝) ∨
      (∃ A : List EntryModel, srvRLogLb γr.raft A ∗ ⌜A.length = n0 ∧ uint.nat m = n0 ∧ restImg γr k0 A v⌝)))

/-- (I-L, step 5) **I-L's certificate of a view `v` stored at `m`**, persistent: `ilCommitR` without the lock side's
`srvPr`. The live part's committed prefix ending at `m` with `v` its `restImg`, or the boot part's prefix of length
`n0`, stored at `n0`, with `v` its `restImg`. The server's hook certificate (`backend.hooksSpec`'s `Hk`) is this at the view and
stored index of the data the hook leaves. -/
def ilCert (γr : ReadNames) (k0 : Nat) (n0 : Nat) (v : GMap GoString backend.BktData) (m : w64) : IProp GF :=
  iprop((∃ B : List EntryModel, srvRLogLb γr.raft B ∗
        ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝) ∨
      (∃ A : List EntryModel, srvRLogLb γr.raft A ∗ ⌜A.length = n0 ∧ uint.nat m = n0 ∧ restImg γr k0 A v⌝))

instance ilCert_persistent (γr : ReadNames) (k0 n0 : Nat) (v : GMap GoString backend.BktData) (m : w64) :
    Persistent (ilCert (GF := GF) γr k0 n0 v m) := by
  unfold ilCert; infer_instance

/-- (I-L) **`ilCommitR` splits** into the lock side's `srvPr` and the persistent certificate `ilCert`. -/
theorem ilCommitR_split (γr : ReadNames) (k0 : Nat) (γls : GName) (n0 : Nat) (v : GMap GoString backend.BktData)
    (m : w64) :
    ilCommitR (GF := GF) γr k0 γls n0 v m ⊢ srvPr γr k0 γls v ∗ □ ilCert γr k0 n0 v m := by
  iunfold ilCommitR
  iintro ⟨Hpr, #Hc⟩
  iframe Hpr
  iunfold ilCert
  imodintro
  iexact Hc

/-- I-L. A link that lends its live counter and accepts it back at the
same state certifies the commit. Its rest rows can start earlier than
the last KV effect. The boot case uses only the shared
counter in `consLk`, so the link's own boot resource stays intact. -/
theorem il_commitW_at (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (L : TLink GF)
    (hL : ∀ s, L.IL γ.ph s ⊢ ∃ e : w64, ⌜uint.Z e ≤ uint.Z s.eff⌝ ∗
      ilLk γr k0 γ.ph.ls {s with eff := e} ∗ (ilLk γr k0 γ.ph.ls {s with eff := e} -∗ L.IL γ.ph s))
    (v : GMap GoString backend.BktData) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvPr γr k0 γ.ph.ls v ⊢
      commitLkW γ L (ilCommitR γr k0 γ.ph.ls (uint.nat γ.ph.m0.1) v) := by
  iintro ⟨#Hinv, Hpr⟩
  iunfold commitLkW
  iintro %s %m %hpd %hok %hge HL
  iunfold consLk at HL
  icases HL with (⟨HB, Hls, %Hp⟩ | ⟨#Hbe, Hl⟩)
  · -- the boot part: the counter's half at the opened stored index, so `srvPr`'s prefix is that long
    iunfold lsOwn at Hls
    iunfold srvPr at Hpr
    icases Hpr with ⟨%A, #HA, HnA, %hrA⟩
    icases monoNatAuthOwn_agree γ.ph.ls _ _ _ _ $$ Hls HnA with %hag
    imodintro
    isplitl [HB Hls]
    · iunfold consLk; ileft; iframe HB; iunfold lsOwn; iframe Hls; ipureintro; exact Hp
    iunfold ilCommitR
    isplitl [HnA]
    · iunfold srvPr
      iexists A
      iframe HA HnA
      ipureintro; exact hrA
    have hm : m = γ.ph.m0.1 := by
      unfold commitOk at hok; rw [Hp] at hok; exact uint_Z_inj.mp (by omega)
    iright; iexists A; iframe HA; ipureintro; exact ⟨hag.2.symm, by rw [hm], hrA⟩
  · -- the live part: `il_commit`
    icases hL s $$ Hl with ⟨%e, %he, Hl, Hclose⟩
    have hm : commitOk {s with eff := e} m := ⟨Int.le_trans he hok.1, hok.2⟩
    icases il_commit γr k0 γ.ph.ls {s with eff := e} m hpd hm v $$ [$Hinv $Hpr $Hl] with ⟨Hpr, Hl, Hc⟩
    imodintro
    isplitl [Hl Hclose]
    · iunfold consLk; iright; iframe Hbe; iapply Hclose $$ Hl
    iunfold ilCommitR
    iframe Hpr
    ileft; iexact Hc

/-- **The wand at I-L's link** (`ilTLink`), from the lock side's `srvPr` at the current backend's counter and the view
`v` the commit persists, and the server's raft-log invariant (persistent). -/
theorem il_commitW (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γb : GName) (v : GMap GoString backend.BktData) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvPr γr k0 γ.ph.ls v ⊢
      commitLkW γ (ilTLink γr k0 γb) (ilCommitR γr k0 γ.ph.ls (uint.nat γ.ph.m0.1) v) := by
  apply il_commitW_at γ γr k0 _ _ v
  intro s
  rw [ilTLink_IL]
  iintro Hl
  iexists s.eff
  isplitr
  · ipureintro; exact Int.le_refl _
  iframe Hl
  iintro Hl
  iexact Hl

/-- (I-L, step 5b) **The server's lock certifies its commits** (`lkCertW`): at I-L's link, the lock side's `srvPr` at
the backend's counter, I-L's certificate `ilCert` at the backend's opened stored index (`il_commitW`,
`ilCommitR_split`). -/
theorem lkCertW_il (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γb : GName) :
    srvRaftLogInv (GF := GF) γr.raft ⊢
      lkCertW γ (ilTLink γr k0 γb) (srvPr γr k0 γ.ph.ls) (ilCert γr k0 (uint.nat γ.ph.m0.1)) := by
  iintro #Hinv
  iunfold lkCertW
  iintro !> %v Hpr
  ihave HW := il_commitW γ γr k0 γb v $$ [$Hinv $Hpr]
  iapply commitLkW_wand $$ HW
  iintro !> %m HR
  iapply ilCommitR_split $$ HR

end defs

end EtcdGrove
end Perennial
