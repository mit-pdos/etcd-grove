/- I-B, I-L. The paid hook identifies the registered physical generation.
Use its held lock at the bbolt commit point. The image reader only has
to handle the current writer, with the apply invariant already open. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingGuard

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The same locked state goes back after the read. A timer can see a
retired file. An apply-retired answer is checked against the registry
before releasing the apply invariant. -/
def incomingRead (γr : ReadNames) (k0 : Nat) (lw γil ρ : GName) (α : ApplyNames)
    (d : mvcc.KBReal) (TM : MetaCI → IProp GF) : IProp GF :=
  let E : CoPset := ((⊤ ∖ ↑d.γB.db.ns) ∖ ↑cmtN) ∖ ↑applyN
  let rows := fun (s : ApplyState) (mi : w64) (w : Bool) (S : Data) (X : VData) =>
    iprop((consInvAt α s mi w ∨ consFrozen α s mi w) ∗ consLk α (crLink γr lw k0 γil) s ∗
      obsInX d.γB d.P (mvccW d.gx) (batchLockInv α TM) S X ∗ srvPrI γr k0 α.ph.ls (rbData d.P S))
  iprop(□ ∀ (s : ApplyState) (mi : w64) (w : Bool) (S : Data) (X : VData),
    £ 1 -∗ ⌜uint.nat α.ph.m0.1 ≤ uint.nat (metaIdx S)⌝ -∗
    ilCertI γr k0 (uint.nat α.ph.m0.1) (rbData d.P S) (metaIdx S) -∗
    rows s mi w S X ={E}=∗ rows s mi w S X ∗
      (applyRetired α ∨ srvRetired ρ ∨ hkSavedRows γr k0 S))

instance incomingRead_persistent (γr : ReadNames) (k0 : Nat) (lw γil ρ : GName) (α : ApplyNames)
    (d : mvcc.KBReal) (TM : MetaCI → IProp GF) :
    Persistent (incomingRead γr k0 lw γil ρ α d TM) := by unfold incomingRead; infer_instance

/-- Check a received snapshot at the physical commit point. Both server
origins use the same saved-index bound. Only the metadata row differs. -/
theorem incomingCommit (fresh : Bool) (c : DataNU) (γc γb ρ : GName)
    (γr : ReadNames) (k0 : Nat) (lw γil : GName) (γ : ApplyNames) (π : ApplyPhys)
    (d : mvcc.KBReal) (D : Data) (hm : metaIs D π.m0)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (path : GoString) (hns : d.γB.db.ns = dbNs path)
    (hP : ciKeys d.P) (hp : ∀ b ∈ mvcc.restBuckets, d.P.RB b = true)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv) :
    let α := γ.withPh (futPhys π d.γB)
    let Lk := crLink (GF := GF) γr lw k0 γil
    let q := (1 : Qp).half.half
    let tag := some (uint.nat π.m0.1)
    let cl := γr.raft.raft.cl
    let T := if fresh then freshRtMeta (GF := GF) cl tag lw else rtMeta cl tag
    let TM := heldClaimRow T lw Ir Q α α.ph d.γB d.P iprop(True) (fun _ => iprop(True))
    srvRaftLogInv γr.raft ∗ bootClosed γb ∗ inv applyN (consInv γ TRow.triv Lk) ∗
      incomingRead γr k0 lw γil ρ α d TM ⊢
      cmtLastLawRLC d.γB d.P (mvccW d.gx) (incomingHeld T γ π d.P lw Ir Q d.γB)
        (srvPrI γr k0 π.ls) (pendingKB c γc γb ρ tag γ π q)
        (incomingCert γr k0 γ π d.P d.γB) (savedLast π.q (uint.nat (metaIdx D))) := by
  intro α Lk q tag cl T TM
  have hcl : cl = c.γ.cl := by unfold cl; rw [hc]
  have hd : (↑applyN : CoPset) ## ↑(dbNs path) := by
    unfold applyN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hcm : (↑applyN : CoPset) ## ↑cmtN := by
    unfold applyN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hF : (↑applyN : CoPset) ⊆ (⊤ ∖ ↑d.γB.db.ns) ∖ ↑cmtN := by
    rw [hns]
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun e => hd p ⟨h, e⟩⟩, fun e => hcm p ⟨h, e⟩⟩
  unfold cmtLastLawRLC
  iintro ⟨#Hlog,#Hcl,#Hi,#Hread⟩ !> %Dl %Dn %S %X Hlc HK Hlast Ho Hpr #Hhook
  iunfold savedLast at Hlast
  icases Hlast with ⟨Hlast,%hb⟩
  icases incomingHeld_floor fresh cl tag γ π d.P lw Ir Q d.γB hP (mvccW d.gx) Dn S X
    $$ [$Ho $Hlast] with ⟨%hle,#Hfloor,#Hds,Ho⟩
  have hs := Nat.le_trans hb hle
  ihave Hnext : savedLast π.q (uint.nat (metaIdx D)) S $$ []
  · iunfold savedLast; iframe Hfloor; ipureintro; exact hs
  iunfold pendingKB at HK
  icases HK with (#Hret | ⟨HG,HK⟩)
  · imodintro; iframe Hnext Ho Hpr; iunfold pendingKB; ileft; iexact Hret
  have hi : uint.nat α.ph.m0.1 ≤ uint.nat (metaIdx S) := by
    rw [metaIdx_of_metaIs hm] at hs; exact hs
  iunfold incomingCert at Hhook
  icases Hhook with ⟨#Hcert,#Hreg⟩
  ihave #Hinv : inv applyN (consInv α TRow.triv Lk) $$ []
  · iExactEq Hi; rfl
  ihave HG : pendingGuard α α.ph q $$ [HG]
  · iExactEq HG; rfl
  ihave Ho : obsInX d.γB d.P (mvccW d.gx) (batchLockInv α TM) S X $$ [Ho]
  · iExactEq Ho; rfl
  iunfold obsInX at Ho
  icases Ho with ⟨Hw,Hb,Htail⟩
  iinv Hinv with Hstate Hclose
  imod Hstate with Hstate
  iunfold openSeedHkI at Hcert
  icases Hcert with (#Hil | #Hdead)
  rotate_left
  · iexfalso
    iapply incomingGuard_notRetired α TRow.triv Lk TM q $$ [$Hstate $Hreg $HG $Hb $Hdead]
  icases incomingGuard_open α TRow.triv Lk TM q $$ [$Hstate $Hreg $HG $Hb] with
    ⟨HG,Hb,%s,%mi,%w,HC,HL,Hback⟩
  iunfold incomingRead at Hread
  imod Hread $$ %s %mi %w %S %X Hlc %hi [] [HC HL Hw Hb Htail Hpr] with
    ⟨⟨HC,HL,Ho,Hpr⟩,Hres⟩
  · iExactEq Hil; rfl
  · isplitl [HC]; · iExactEq HC; rfl
    isplitl [HL]; · iExactEq HL; rfl
    isplitl [Hw Hb Htail]; · iunfold obsInX; iframe Hw Hb Htail
    iExactEq Hpr; rfl
  ihave Hstate := Hback $$ [$HC $HL]
  icases Hres with (#Hdead | Hres)
  · iunfold obsInX at Ho
    icases Ho with ⟨-,Hb,-⟩
    iexfalso
    iapply incomingGuard_notRetired α TRow.triv Lk TM q $$ [$Hstate $Hreg $HG $Hb $Hdead]
  imod Hclose $$ [Hstate] with _
  · imodintro; iexact Hstate
  icases Hres with (#Hret | Hrows)
  · imodintro
    isplitr [Hnext Ho Hpr]; · iunfold pendingKB; ileft; iexact Hret
    iframe Hnext
    isplitl [Ho]; · iExactEq Ho; rfl
    iExactEq Hpr; rfl
  ihave #Hhk : srvHk γr k0 (uint.nat π.m0.1) d.P S $$ []
  · iunfold srvHk; iapply ilCertI_to_ilCert; iExactEq Hil; rfl
  ihave #Himg := hkSavedRows_image c.γ γr k0 (uint.nat π.m0.1) d.P S hp hc hpin $$ [$Hlog $Hhk $Hrows]
  imod srvHk_conf γr k0 (uint.nat π.m0.1) d.P S hp hpin.1 d.γB path hns $$ [$Hlog $Hhk] with Hconf
  ihave #Hdb : dbCertS c.γ (openTag tag (uint.nat (metaIdx D))) S $$ [Hconf]
  · iunfold dbCertS
    iframe Himg
    rw [← hcl]
    isplitl [Hconf]; · iExactEq Hconf; rfl
    isimp only [metaIdx_of_metaIs hm]
    by_cases hzero : uint.nat π.m0.1 = 0
    · iunfold dsRt at Hds
      iunfold dsRt
      icases Hds with (%hz | Ht | %heq)
      · ileft; ipureintro; exact hz
      · iright; ileft; iexact Ht
      have he := Option.some_inj.mp heq
      ileft; ipureintro; word
    rw [openTag, ite_eq_left (show tag = some (uint.nat π.m0.1) ∧ 0 < uint.nat π.m0.1 from ⟨rfl,Nat.pos_of_ne_zero hzero⟩)]
    iexact Hds
  imod commit35_step c γc γb tag (uint.nat (metaIdx D)) Dl Dn S hb hle $$ Hcl HK Hdb with HK
  imodintro
  isplitl [HG HK]
  · iunfold pendingKB; iright; iframe HK; iExactEq HG; rfl
  iframe Hnext
  isplitl [Ho]; · iExactEq Ho; rfl
  iExactEq Hpr; rfl

end Perennial.EtcdGrove.etcd_dist.Skel
