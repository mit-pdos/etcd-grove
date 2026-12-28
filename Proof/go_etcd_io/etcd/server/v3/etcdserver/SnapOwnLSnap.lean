/- Lean-first (no Rocq counterpart).

**The snapshot trigger's resources past a batch, at the start mode** (d4-hSC lentstart, 2026-12-11; ledger "d4-hSC
lentstart: `snapshot`/`snapshotIfNeededAndCompactRaftLog.specBatch` take the removal facts at entry"): what
`applyAll.specBatch lent`'s proof hands `snapshotIfNeededAndCompactRaftLog.specBatch` (`Release`'s directory at removal
facts `Rm`, the supply `srvRmSup` of the facts below the applied index `ai'` and its resource `Rt`), and the rows at the
new ghost index `g'` once `Rt` is back (`srvSnapOwnL_snap`):

* at `none`, the server's removal counter raised to `ai'` (`snapRm_raise`), the facts from it at once (`srvSnapDir_sup`,
  `Rt := True`);
* at a lent start `some L`, the ticket moved to `g'` (`SrvLent.monoOpt`), `Rt` the backend's rows with the ticket
  (`srvSnapResL (some L) … g'`), the supply the mode's floor raise at the durable commit (`SrvLent.rmOpt`: for the
  member's store, the P15 2+3 batch's law, `dataFloorDur.law`; a hypothesis until it lands).

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapOwnL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRmSup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyAllSnapLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section snap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A lent start's floor raise at the durable commit** (see the file header): from the snapshot's commit synced at a
consistent index at least `ai`, the backend's rows with the ticket at an index `a ≥ ai` give the removal facts below
`ai` and the local hook at `ai`, the rows kept. Trivial at `none` (the server's counter supplies them). -/
def SrvLent.rmOptTH (TMf : Cluster → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMfh : Cluster → ApplyNames → TMFam GF) : Option (SrvLent GF) → Prop
  | none => True
  | some L => ∀ (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster) (a ai : w64), uint.Z ai ≤ uint.Z a →
      ⊢ srvRmSup E ai L.Rm (srvSnapResL (some L) s E γA cl a (TMf cl) (TMfh cl)) L.Own L.Cb L.Hn

/-- `SrvLent.rmOptTH` at the lock's held family (ledger "Amendment D1 held family, layer 2": the statement before). -/
def SrvLent.rmOptT (TMf : Cluster → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (lent : Option (SrvLent GF)) : Prop :=
  SrvLent.rmOptTH TMf (fun cl _ => TMf cl) lent

/-- `SrvLent.rmOptT` at the default batch-lock family (`metaTMR cl`; the statement before ledger "Amendment D1 run
loop"). -/
def SrvLent.rmOpt (lent : Option (SrvLent GF)) : Prop :=
  SrvLent.rmOptT (@metaTMR _ _ _ _ _) lent

/-- `Release`'s directory from the snapshot path's bundle at removal facts `Rm` (`srvSnapDir_of_RO` at `srvSnapROL`). -/
theorem srvSnapDirR_of_ROL (Rm : w64 → IProp GF) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (id : w64) :
    srvMemberIDAddr s ↦□ id ∗ srvSnapROL (GF := GF) Rm s ci E γr ⊢ srvSnapDirR γr.raft.raft id s Rm := by
  iintro ⟨#Hmid, #Hro⟩
  iunfold srvSnapROL at Hro
  icases Hro with ⟨%cfg, %ss, %hk, %lgh, %stp, %γd, %idm, %al, %ast, %lp, %cl, %ps, %dir, %d, %Hp,
    #HL, #Hzl, #HD, #HF, #HFg, #Hvo, #HQ, #HW, #HSs, #HSi, #HH, #HHi, #HSt, #HM, #Hinv,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hsws⟩
  icombine Hmid HM gives %hidm
  subst hidm
  obtain ⟨-, -, -, hsl, -⟩ := Hp
  iunfold srvSnapDirR
  iexists stp, ss, config.snapDirOf cfg.DataDir', γd, srvImageM γr.raft.raft
  iunfold rnSnapInv
  iframe HSt HSi Hinv Hsws
  ipureintro; exact hsl

/-- **The snapshot trigger's resources past a batch** (see the file header): from the rows at the ghost index `g`, for
the new ghost index `g' ≥ g` and the applied index `ai' ≤ g'`: `Release`'s directory at some removal facts `Rm`, a
resource `Rt` and the supply of the facts below `ai'` over it, and the rows at `g'` once `Rt` is back. -/
theorem srvSnapOwnL_snap (lent : Option (SrvLent GF)) (hmono : SrvLent.monoOpt lent)
    -- (ledger "Amendment D1 run loop") the floor raise at the batch-lock family `TMf` (default `metaTMR`: `rmOpt`)
    {TMf : Cluster → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF}
    -- (ledger "Amendment D1 held family, layer 2") the stop channels' held family, carried
    {TMfh : Cluster → ApplyNames → TMFam GF} (hrm : SrvLent.rmOptTH TMf TMfh lent)
    (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) (g g' ai' : w64) (h : uint.Z g ≤ uint.Z g')
    (hag : uint.Z ai' ≤ uint.Z g') (id : w64) :
    srvMemberIDAddr s ↦□ id ∗ srvSnapOwnL (GF := GF) lent s ci E γr γA g (TMf γr.raft.raft.cl) (TMfh γr.raft.raft.cl) ⊢
      |==> ∃ (Rm : w64 → IProp GF) (Rt : IProp GF),
      srvSnapDirR γr.raft.raft id s Rm ∗ Rt ∗ srvRmSup E ai' Rm Rt (SrvLent.ownOpt lent) (SrvLent.cbOpt lent) (SrvLent.hnOpt lent) ∗
        (Rt -∗ srvSnapOwnL lent s ci E γr γA g' (TMf γr.raft.raft.cl) (TMfh γr.raft.raft.cl)) := by
  iintro ⟨#Hmid, H⟩
  ihave H := srvSnapOwnL_mono lent hmono s ci E γr γA g g' h (TMf γr.raft.raft.cl) (TMfh γr.raft.raft.cl) $$ H
  cases lent with
  | none =>
    dsimp only [srvSnapOwnL, SrvLent.ownOpt, SrvLent.cbOpt, SrvLent.hnOpt]
    icases H with ⟨%γm, %c, #Hsro, %Hc, Hγm, Hsres⟩
    imod snapRm_raise γm ai' g' c Hc (by word) $$ Hγm with ⟨%c', %Hc', Hγm, #Hrmlb⟩
    ihave #Hsdir := srvSnapDir_of_RO s ci E γr γm id $$ [Hmid Hsro]
    · iframe Hmid Hsro
    ihave ⟨%Rm, #HsdR, #HrmS⟩ := srvSnapDir_sup γr.raft.raft id s γm E ai' $$ [Hsdir Hrmlb]
    · iframe Hsdir Hrmlb
    imodintro
    iexists Rm, iprop(True)
    isplitr; · iexact HsdR
    isplitr; · itrivial
    isplitr; · iexact HrmS
    iintro -
    iexists γm, c'
    iframe Hsro Hγm Hsres
    ipureintro; exact Hc'
  | some L =>
    dsimp only [srvSnapOwnL, SrvLent.ownOpt, SrvLent.cbOpt, SrvLent.hnOpt]
    icases H with ⟨#Hro, #Hrow, Hres⟩
    ihave #HsdR := srvSnapDirR_of_ROL L.Rm s ci E γr id $$ [Hmid Hro]
    · iframe Hmid Hro
    ihave #HrmS := hrm s E γA γr.raft.raft.cl g' ai' hag
    imodintro
    iexists L.Rm, srvSnapResL (some L) s E γA γr.raft.raft.cl g' (TMf γr.raft.raft.cl) (TMfh γr.raft.raft.cl)
    iframe HsdR HrmS Hres
    iintro Hres
    isplitr
    · iexact Hro
    iframe Hrow Hres

end snap

end EtcdGrove
end Perennial
