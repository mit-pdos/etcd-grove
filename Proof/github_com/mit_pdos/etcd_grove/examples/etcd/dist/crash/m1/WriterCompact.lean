/- I-L. The compaction writer under the batch lock.
Apply retains an eighth of the revision. The other eighth normally sits in the
link at the processed prefix. Between the hook and the scheduled-revision put,
the link holds the unique unbump witness instead. On a successful put the writer
moves both last-write halves and returns the updated eighth before unlock.
Restore can temporarily carry the MVCC mirror and the revision together. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchClose
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyCmpArmOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BatchWrites
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.CompactArm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyRec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentKey
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentMeta
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentFloor

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 880000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

def revisionLink (γr : ReadNames) (lw : GName) : TLink GF :=
  let L := srvLink (GF := GF) γr.raft.raft lw
  ⟨L.B, fun π s => iprop((L.IL π s ∗
    ((∃ (nm : SrvLate) (D : List EntryModel), latePub lw nm ∗ srvRLogLb γr.raft D ∗
         ⌜uint.Z s.p = uint.Z γr.raft.ai0 + D.length⌝ ∗
         ghostVar nm.γs.cr (1 : Qp).half.half.half (crevOf γr.kv D)) ∨
      (⌜s.pending = true⌝ ∗ unbumpWit lw))) ∨
      (∃ nm : SrvLate, latePub lw nm ∗ lentAt nm s)), by infer_instance, fun _ _ => by infer_instance⟩

def crLink (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName) : TLink GF :=
  writerLink (writeLink (revisionLink γr lw)) γr k0 γil

theorem revExtract (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (s : ApplyState) (nm : SrvLate) (A : List EntryModel)
    (hp : s.pending = true) (hA : uint.Z s.p = uint.Z γr.raft.ai0 + A.length) :
    latePub lw nm ∗ srvRLogLb γr.raft A ∗ consLk (GF := GF) γ (crLink γr lw k0 γil) s ⊢
    consLk γ (writerLink (srvLink γr.raft.raft lw) γr k0 γil) s ∗
      lastWriteHalf γ.ph.q s.eff ∗ (ghostVar nm.γs.cr (1 : Qp).half.half.half (crevOf γr.kv A) ∨
       (⌜s.pending = true⌝ ∗ unbumpWit lw)) := by
  simp only [consLk, crLink, writerLink, writeLink, revisionLink]
  iintro ⟨#Hn,#HA,(⟨HB,-⟩ | ⟨He,⟨(⟨HL,Hr⟩ | ⟨%n,#Hpub2,Hlent⟩),Hw⟩,Hrest⟩)⟩
  · iexfalso
    icases HB with ⟨HB,-⟩
    iapply srvLink_B_pub γr.raft.raft lw nm $$ [$Hn $HB]
  rotate_left
  · iunfold lentAt at Hlent
    icases Hlent with ⟨%h,-⟩
    simp [hp] at h
  isplitl [He HL Hrest]
  · iright; iframe He HL Hrest
  iframe Hw
  icases Hr with (⟨%nm',%D,#Hn',#HD,%hd,Hcr⟩ | Hd)
  · iunfold latePub at Hn Hn'
    icombine Hn Hn' gives %heq
    have hh := Option.some_inj.mp heq.2
    subst nm'
    ihave %h := srvRLogLb_eq_of_len γr A D (by omega) $$ [$HA $HD]
    subst D
    ileft; iexact Hcr
  iright; iexact Hd

theorem revPut (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (s : ApplyState) (nm : SrvLate) (A : List EntryModel)
    (hA : uint.Z s.p = uint.Z γr.raft.ai0 + A.length) :
    latePub lw nm ∗ srvRLogLb γr.raft A ∗
      consLk (GF := GF) γ (writerLink (srvLink γr.raft.raft lw) γr k0 γil) s ∗
      lastWriteHalf γ.ph.q s.eff ∗ (ghostVar nm.γs.cr (1 : Qp).half.half.half (crevOf γr.kv A) ∨
       (⌜s.pending = true⌝ ∗ unbumpWit lw)) ⊢ consLk γ (crLink γr lw k0 γil) s := by
  simp only [consLk, crLink, writerLink, writeLink, revisionLink]
  iintro ⟨#Hn,#HA,(HB | ⟨He,HL,Hrest⟩),Hw,Hr⟩
  · ileft; iexact HB
  iright; iframe He Hw Hrest; ileft; iframe HL
  icases Hr with (Hcr | Hd)
  · ileft; iexists nm,A; iframe Hn HA Hcr; ipureintro; exact hA
  iright; iexact Hd

/-- Move the link share to the hook while the batch is still locked. -/
theorem crTake (γ : ApplyNames) (q : Qp) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (st : ApplyState) (nm : SrvLate) (A : List EntryModel)
    (hA : uint.Z st.p = uint.Z γr.raft.ai0 + A.length) (hp : st.pending = true) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr lw k0 γil)) ∗
      latePub lw nm ∗ srvRLogLb γr.raft A ∗ applyThreadQ γ q st ∗ unbumpWit lw
    ={⊤}=∗ applyThreadQ γ q st ∗ ghostVar nm.γs.cr (1 : Qp).half.half.half (crevOf γr.kv A) := by
  let Lk := crLink (GF := GF) γr lw k0 γil
  iintro ⟨#Hinv,#Hn,#HA,Hst,Hu⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with
    ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hrest⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq

  icases revExtract γ γr lw k0 γil st nm A hp hA $$ [$Hn $HA $HL] with ⟨HL,Hw,(Hcr | ⟨-,Hu'⟩)⟩
  rotate_left
  · iexfalso
    iunfold unbumpWit at Hu Hu'
    icases Hu with ⟨%n,#Hp,Hu⟩
    icases Hu' with ⟨%n',#Hp',Hu'⟩
    iunfold latePub at Hp Hp'
    icombine Hp Hp' gives %heq
    have h := Option.some_inj.mp heq.2
    subst n'
    iapply token_exclusive n.γu $$ Hu Hu'
  ihave HL := revPut γ γr lw k0 γil st nm A hA $$ [HL Hu Hw]
  · iframe Hn HA HL Hw; iright; iframe Hu; ipureintro; exact hp
  imod Hclose $$ [Hci Hr HL Hk Hs Hrest] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l st st mi w (Int.le_refl _) st.eff st.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    isplitl [Hk]
    · iexact Hk
    isplitl [Hs]
    · iexact Hs
    iexact Hrest
  imodintro
  iframe Hcr
  iunfold applyThreadQ; iframe Hst Hcu

-- A lease-primary entry cannot change the compaction revision.
private theorem claim_unchanged_of_compaction (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (hchange : crevOf γk A < crevOf γk (A ++ [m])) :
    kvClaim γk (A ++ [m]) = kvClaim γk A := by
  apply kvClaim_snoc_nonLP
  intro rq hd hkind
  rw [crevOf_snoc] at hchange
  simp [kvCrevEntry, hd, apply.dispatchCrev, hkind] at hchange

/-- Close the pending entry and advance its last real write in one update. -/
theorem crRelease (q : Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)

    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hchange : crevOf γr.kv A < crevOf γr.kv (A ++ [m]))
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      ghostVar E.γs.cr (1 : Qp).half.half.half (crevOf γr.kv (A ++ [m])) -∗
      batchWrites γw γ.ph.q γ.ph.m0.1 -∗ applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ (unbumpWit γw ∗ batchWrites γw γ.ph.q γ.ph.m0.1) := by
  have hstep : (iprop(batchWrites γw γ.ph.q γ.ph.m0.1 ∗ ghostVar E.γs.cr (1 : Qp).half.half.half (crevOf γr.kv (A ++ [m])) ∗
      srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))) ∗
      consLk γ (crLink γr γw k0 γil) s ⊢ |==> ((unbumpWit γw ∗ batchWrites γw γ.ph.q γ.ph.m0.1) ∗
        consLk γ (crLink γr γw k0 γil) ⟨s.k,s.k,s.k,false⟩) := by

    iintro ⟨⟨Hbw,Hcr, #HP, #HB⟩, HL⟩
    ihave #Hp := HP
    iunfold srvLatePub at Hp
    icases Hp with ⟨%nm, #Hp, %he⟩
    rw [← he.1]
    ihave #HA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append _ _) $$ HB
    icases revExtract γ γr γw k0 γil s nm A hp (by omega) $$ [$Hp $HA $HL] with ⟨HL,Hw,(Hold | ⟨-,Hu⟩)⟩
    · icombine Hold Hcr gives %hc
      exact absurd hc.2 (Int.ne_of_lt hchange)
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hp $HL] with ⟨HL, Hil⟩
    ihave Hstep : iprop(|==> (unbumpWit γw ∗ consLk γ (srvLink γr.raft.raft γw) ⟨s.k,s.k,s.k,false⟩))
        $$ [Hu HL]
    · iapply lkStep_srvLink_closeId γ γr.raft.raft γw _ s hk
        (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm)
        (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm
          (claim_unchanged_of_compaction γr.kv A m hchange))
      iframe Hu HP HB HL
    imod Hstep with ⟨Hu, HL⟩
    have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z s.k := by simp; omega
    ihave #Hreach : ilReach γr (uint.Z s.k) $$ []
    · iunfold ilReach
      iexists (A ++ [m])
      iframe HB
      ipureintro; exact hc.symm
    ihave #Hid : ilIdRow γr k0 (uint.Z s.k) $$ []
    · iunfold ilIdRow
      iintro !> %A' #HA %ha
      have hl : A'.length = (A ++ [m]).length := by simp; omega
      ihave %he := srvRLogLb_eq_of_len γr A' (A ++ [m]) hl $$ [$HA $HB]
      ipureintro; rw [he, List.dropLast_concat]; exact hiI
    imod restLink_kv γr k0 γ.ph.ls s hk $$ [$Hid $Hreach $Hil] with Hil
    imod batchWrites_close γw γ.ph.q γ.ph.m0.1 s.eff s.k nm $$ [$Hp $Hbw $Hw] with ⟨Hbw,Hw⟩
    imodintro
    iframe Hu Hbw

    iapply revPut γ γr γw k0 γil ⟨s.k,s.k,s.k,false⟩ nm (A ++ [m]) hc.symm
    iframe Hp HB Hw
    isplitr [Hcr]
    · iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hp $HL $Hil]
    ileft; iexact Hcr
  iintro #Hinv #Hp #Hlb Hu Hbw Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (writes_doneRQ (Rw := TRow.triv) γ q s hp _ _ _ hstep) $$ Hinv Ht [Hu Hbw] Hst
  iframe Hu Hbw Hp Hlb


open go_etcd_io.etcd.server.v3.etcdserver.cindex
theorem crHook (γr : ReadNames) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel)
    (Trip : w64 → w64 → w64 → IProp GF) (q : Qp) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName)
    (f : GoFunc) (d : mvcc.KBReal) (st : ApplyState) (i t rt : w64) (b : GoInterface)
    (BL : Loc → backend.RView → IProp GF) (hf : f ≠ func.nil)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be ∧ BL = apply.bkRd d)

    (hlen : uint.Z st.p = uint.Z γr.raft.ai0 + A.length) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr lw k0 γil)) ∗
      srvLatePub lw γr E ∗ srvRLogLb γr.raft A ∗ hookAt Trip q γ ci cl TM lw #f ⊢
      mvcc.api.hookRun (batchLockInv γ TM) f
        iprop(applyThreadQ γ q st ∗ ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗
          ⌜st.pending = false ∧ i = st.p + 1 ∧ uint.Z st.p < uint.Z i ∧
            uint.Z (ciEff γ st.k) < uint.Z i ∧ stLoaded γ st = st⌝ ∗ □ Trip i t rt ∗ unbumpWit lw)
        iprop((hookDone γ TM ∗ applyThreadQ γ q { st with k := i, pending := true } ∗
          ciApplying ci i t ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false  ) ∗ ghostVar E.γs.cr (1 : Qp).half.half.half (crevOf γr.kv A))

        BL := by
  iintro ⟨#Hinv,#Hpub,#HA,#Hhook⟩
  iunfold srvLatePub at Hpub
  icases Hpub with ⟨%nm,#Hn,%he⟩
  ihave Hh := hookAt_runQ Trip q γ ci cl TM lw f d st i t rt b (unbumpWit lw) BL hf hrd $$ Hhook
  rw [mvcc.api.hookRun_some _ _ _ _ _ hf, mvcc.api.hookRun_some _ _ _ _ _ hf]
  icases Hh with #Hh
  iintro !> %rtx %rv %Φ !> ⟨HP,Hpre,Hbl⟩ HΦ
  iapply wp_fupd
  iapply Hh $$ %rtx %rv [HP Hpre Hbl] [HΦ]
  · iframe HP Hpre Hbl
  inext
  iintro ⟨⟨Hdone,Hst,Happ,Hrtm,Hbe,Hl,Hu⟩,Hbl⟩
  imod crTake γ q γr lw k0 γil {st with k := i, pending := true} nm A hlen rfl
    $$ [$Hinv $Hn $HA $Hst $Hu] with ⟨Hst,Hcr⟩
  imodintro; iapply HΦ
  rw [← he.1]
  iframe Hdone Hst Happ Hrtm Hbe Hl Hcr Hbl


def withWrites (γ : ApplyNames) (lw : GName) (TM : MetaCI → IProp GF) (mm : MetaCI) :=
  iprop(TM mm ∗ batchWrites lw γ.ph.q γ.ph.m0.1)

theorem crClose (γ : ApplyNames) (q : Qp) (γr : ReadNames) (E : apply.AEnv GF)
    (lw : GName) (k0 : Nat) (γil : GName) (st : ApplyState) (A : List EntryModel) (m : EntryModel)
    (ci : Loc) (TM : MetaCI → IProp GF) (rt : w64) (b : GoInterface)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z m.index)
    (hk : uint.Z m.index = uint.Z st.p + 1)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hchange : crevOf γr.kv A < crevOf γr.kv (A ++ [m]))
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A)
    (hTM : ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr lw k0 γil)) ∗
      srvLatePub lw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    (hookDone γ TM ∗ applyThreadQ γ q { st with k := m.index, pending := true } ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false) ∗
      ghostVar E.γs.cr (1 : Qp).half.half.half (crevOf γr.kv (A ++ [m])) ={⊤}=∗
    batchLockInv γ TM ∗ (applyThreadQ γ q ⟨m.index,m.index,m.index,false⟩ ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ unbumpWit lw) := by
  iintro ⟨#Hinv,#Hpub,#HB⟩ ⟨⟨Hdone,Hst,Happ,Hrtm,Hbe,Hl⟩,Hcr⟩
  iunfold hookDone at Hdone
  icases Hdone with ⟨%mm,Hmt,HTM,#Hreg⟩
  icases hTM mm $$ HTM with ⟨Hbw,Hback⟩
  imod crRelease q γ { st with k := m.index, pending := true } γr lw E k0 γil A m rfl hk hlen hid hchange hiI
    $$ Hinv Hpub HB Hcr Hbw Hst with ⟨Hst,Htok,Hu,Hbw⟩
  ihave HTM := Hback $$ Hbw
  imodintro
  iframe Happ Hrtm Hbe Hl Hu Hst
  iunfold batchLockInv; iexists mm; iframe; iexact Hreg

/-- Supply the successful hook at the contract used by the concrete Apply method. -/
theorem crContract (E : apply.AEnv GF)
    (γ : ApplyNames) (q : Qp) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (st : ApplyState) (A : List EntryModel) (m : EntryModel)
    (ci : Loc) (TM : MetaCI → IProp GF) (rt : w64) (b : GoInterface)
    (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (d : mvcc.KBReal) (rev : w64) (hf : E.f ≠ func.nil)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z m.index)
    (hk : uint.Z m.index = uint.Z st.p + 1)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A)
    (hrev : crevOf γr.kv (A ++ [m]) = apply.cmpRevAfter (crevOf γr.kv A) rev)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be)
    (hTM : ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)) :
    let Pre := iprop(applyThreadQ γ q st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗
          ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
            uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗ □ Trip m.index m.term rt ∗ unbumpWit lw)
    let Post := iprop(applyThreadQ γ q ⟨m.index,m.index,m.index,false⟩ ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ unbumpWit lw)
    let Q := iprop(hookDone γ TM ∗ applyThreadQ γ q { st with k := m.index, pending := true } ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false)
    Pre ∗ inv applyN (consInv γ TRow.triv (crLink γr lw k0 γil)) ∗ srvLatePub lw γr E ∗
      srvRLogLb γr.raft (A ++ [m]) ∗ hookAt Trip q γ ci cl TM lw #E.f ⊢
      apply.cmpCS true E (batchLockInv γ TM) Pre Q Post (apply.bkRd d) rev := by
  intro Pre Post Q
  iintro ⟨Hpre,#Hinv,#Hpub,#HL,#Hhook⟩
  simp only [apply.cmpCS, Bool.true_eq_false, ite_false, apply.cmpLoanHalf]
  iframe Hpre
  isplitr; · ipureintro; exact hf
  iexists (crevOf γr.kv A)
  ihave #HA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append _ _) $$ HL
  isplitr
  · iapply crHook γr E k0 γil A Trip q γ ci cl TM lw E.f d st m.index m.term rt b
      (apply.bkRd d) hf (fun h => ⟨(hrd h).1,(hrd h).2.1,(hrd h).2.2,rfl⟩)
      (by omega) $$ [$Hinv $Hpub $HA $Hhook]
  iintro %hlt
  have he : crevOf γr.kv (A ++ [m]) = sint.Z rev := by
    rw [hrev]; exact ite_eq_left hlt
  rw [← he]
  iapply crClose γ q γr E lw k0 γil st A m ci TM rt b hlen hk hid (by omega) hiI hTM
  iframe Hinv Hpub HL

/-- The linked writer retains an eighth on the apply thread even when its
rest-bucket predicate is identical to an ordinary writer's. -/
theorem cmpOwn_srv (E : apply.AEnv GF) (c : Int) :
    apply.cmpOwn E c true = iprop(mvccOpen E.γ ∗ ghostVar E.γs.cr (1 : Qp).half.half.half c) := by
  rfl

/-- Apply owns Pre separately until the store backend is known. Its
compaction hook is the one for that backend and that request revision. -/
theorem crBkToks (E : apply.AEnv GF) (Ch : apply.KChan GF) (hloan : Ch.loan = true)
    (d : mvcc.KBReal) (hd : E.BkTie = srvBkTie d)
    (c : apply.Chain) (rq : apply.IRRModel) (log : mvcc.Log) (T : List w64) (X : apply.Outcome → Prop)
    (Pre Q Post : IProp GF) (cl rev : w64)
    (hk : apply.dispatchKind rq = .compaction) (hs : rq.compaction = some rev) :
    apply.bkWT d ∗ apply.bkRT d ∗
      (Pre -∗ apply.cmpCS true E (E.Pk d) Pre Q Post (apply.bkRd d) rev) ⊢
      apply.bkToks true E Ch c rq log T X Pre Q Post cl apply.bkRd := by
  have hr : apply.cmpLoanRev true Ch rq = some rev := by
    simp [apply.cmpLoanRev, hk, hs, hloan]
  unfold apply.bkToks
  simp only [hr, hd]
  iintro ⟨Hwt,Hrt,Hcs⟩ %B HT
  iunfold srvBkTie at HT
  icases HT with %hB
  subst B
  iframe Hwt Hrt Hcs
  iunfold srvBkTie; ipureintro; rfl

/-- Construct the Compact tokens before entering Apply. The intermediate
predicate is private to the hook. While the writer borrows the revision,
the batch lock holds the unbumped witness until the write closes. -/
theorem crContractBkToks (E : apply.AEnv GF)
    (γ : ApplyNames) (q : Qp) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (st : ApplyState) (A : List EntryModel) (m : EntryModel)
    (ci : Loc) (TM : MetaCI → IProp GF) (rt : w64) (b : GoInterface)
    (Trip : w64 → w64 → w64 → IProp GF) (cl : Cluster) (d : mvcc.KBReal) (hf : E.f ≠ func.nil)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z m.index)
    (hk : uint.Z m.index = uint.Z st.p + 1)
    (ht : m.typ = W32 0) (hne : m.data ≠ []) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be)
    (hd : E.BkTie = srvBkTie d) (hpk : E.Pk d = batchLockInv γ TM)
    (hTM : ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm))
    (Ch : apply.KChan GF) (hloan : Ch.loan = true)
    (c : apply.Chain) (rq : apply.IRRModel) (log : mvcc.Log) (T : List w64)
    (X : apply.Outcome → Prop) (claim : w64)
    (hdec : apply.irrDecode m.data = some rq) (hcp : compactPropOk rq) :
    let Pre := iprop(applyThreadQ γ q st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗
          ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
            uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗ □ Trip m.index m.term rt ∗ unbumpWit lw)
    let Post := iprop(applyThreadQ γ q ⟨m.index,m.index,m.index,false⟩ ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ unbumpWit lw)
    apply.bkWT d ∗ apply.bkRT d ∗ kvInv γr.raft γr.kv ∗ inv applyN (consInv γ TRow.triv (crLink γr lw k0 γil)) ∗
      srvLatePub lw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗ hookAt Trip q γ ci cl TM lw #E.f ⊢
      |={⊤}=> ∃ Q : IProp GF, apply.bkToks true E Ch c rq log T X Pre Q Post claim apply.bkRd := by
  intro Pre Post
  iintro ⟨Hwt,Hrt,#Hkv,#Hinv,#Hpub,#HL,#Hhook⟩
  have hkind := hcp.1.1
  obtain ⟨rev, hs, -⟩ := hcp.1.2
  have hid := kvModel_snoc_cmp γr.kv A m rq hdec hcp
  have hiI := noRestChange γr k0 A m rq ht hne hdec (by rw [hkind]; unfold keepsRest; decide)
  -- The log fold dispatches through the initial chain. The KV invariant
  -- excludes a corrupt wrapper, which would stop before the backend.
  imod kvInvOn_ch0 γr.raft γr.kv $$ Hkv with %hch
  have hrev : crevOf γr.kv (A ++ [m]) = apply.cmpRevAfter (crevOf γr.kv A) rev := by
    rw [crevOf_snoc]
    unfold kvCrevEntry
    rw [ite_eq_left ht, ite_eq_right hne, hdec, decide_eq_true hv]
    simp [apply.dispatchCrev, hkind, hch, hs, apply.alarmChain, apply.baseChain, apply.chainCompacts]
  imodintro
  let Q := iprop(hookDone γ TM ∗ applyThreadQ γ q { st with k := m.index, pending := true } ∗
    ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false)
  iexists Q
  iapply crBkToks E Ch hloan d hd c rq log T X Pre Q Post claim rev hkind hs $$ [$Hwt $Hrt]
  iintro Hpre
  rw [hpk]
  iapply crContract E γ q γr lw k0 γil st A m ci TM rt b Trip cl d rev hf hlen hk hid hiI hrev hrd hTM
    $$ [$Hpre $Hinv $Hpub $HL $Hhook]

/-- The predicate installed with the server's post-lock callback. The
callback needs no last-write share to run. Its caller needs to know where
to borrow that share from the returned row before releasing the mutex. -/
def crHookAt (Tripc : Cluster → w64 → w64 → w64 → IProp GF) (q : Qp)
    (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName) (f : val) : IProp GF :=
  iprop(hookAt (Tripc cl) q γ ci cl TM lw f ∗
    ⌜∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)⌝)

instance crHookAt_persistent (Tripc : Cluster → w64 → w64 → w64 → IProp GF) (q : Qp)
    (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (lw : GName) (f : val) :
    Persistent (crHookAt Tripc q γ ci cl TM lw f) := by
  unfold crHookAt; infer_instance

theorem crHookAt_kit (q : Qp) (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (h : ∀ cl greg gdn i t rt, Tripc cl i t rt ⊢ CIPc cl greg gdn i t rt) :
    ciKitOk q CIPc Tripc (crHookAt Tripc q) := by
  refine ⟨?_,h⟩
  intro γ ci cl TM lw f
  unfold crHookAt
  iintro ⟨Hhook,-⟩
  iexact Hhook

/-- The installed hook carries the law for lending the batch half. The
revision moves only inside the successful compaction callback. -/
theorem normalCmpOps_cr (γil : GName) (qo : Option Qp)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (k : ReadNames → Nat → Nat) :
    NormalCmpOps (fun γr k0 lw => crLink γr lw (k γr k0) γil) qo Tripc (crHookAt Tripc (qo.getD (1 : Qp).half))
      (fun γ lw => { srvApi.srvChan γ lw with loan := true }) := by
  intro γ TM γr lw E k0 A m st ci b rt d c rq log T hf hd hpk hrd hlen hpre ht hne hv hdec hcp _
  have hk : uint.Z m.index = uint.Z st.p + 1 := by
    have hi := hpre.2.1
    have hlt := hpre.2.2.1
    rw [hi] at hlt ⊢; word
  simp only [applyThreadOpt_eq_Q]
  iintro ⟨Hwt,Hrt,Hkv,Hinv,Hlp,HL,Hhook⟩
  iunfold crHookAt at Hhook
  icases Hhook with ⟨Hhook,%hTM⟩
  iapply crContractBkToks E γ (qo.getD (1 : Qp).half) γr lw (k γr k0) γil st A m ci TM rt b
    (Tripc γr.raft.raft.cl) γr.raft.raft.cl d hf hlen.symm hk ht hne hv hrd hd hpk hTM
    { srvApi.srvChan γ lw with loan := true } rfl c rq log T (fun _ => True) (kvClaim γr.kv A) hdec hcp
    $$ [$Hwt $Hrt $Hkv $Hinv $Hlp $HL $Hhook]

/-- A released batch rules out the pending case. During replacement, the
snapshot thread may hold the revision share along with the MVCC mirror. -/
theorem crPeek (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (s : ApplyState) (nm : SrvLate) :
    latePub lw nm ∗ consLk (GF := GF) γ (crLink γr lw k0 γil) s ⊢
    (⌜s.pending = true⌝ ∗ unbumpWit lw) ∨
    (consLk γ (writerLink (srvLink γr.raft.raft lw) γr k0 γil) s ∗
      lastWriteHalf γ.ph.q s.eff ∗ ∃ A : List EntryModel, srvRLogLb γr.raft A ∗
      ⌜uint.Z s.p = uint.Z γr.raft.ai0 + A.length⌝ ∗
      ghostVar nm.γs.cr (1 : Qp).half.half.half (crevOf γr.kv A)) ∨
      (lentAt nm s ∗ (lentAt nm s -∗ consLk γ (crLink γr lw k0 γil) s)) := by
  simp only [consLk, crLink, writerLink, writeLink, revisionLink]
  iintro ⟨#Hn,(⟨HB,-⟩ | ⟨He,⟨(⟨HL,Hr⟩ | ⟨%n,#Hpub2,Hlent⟩),Hw⟩,Hrest⟩)⟩
  · iexfalso
    icases HB with ⟨HB,-⟩
    iapply srvLink_B_pub γr.raft.raft lw nm $$ [$Hn $HB]
  rotate_left
  · iunfold latePub at Hn Hpub2
    icombine Hn Hpub2 gives %heq
    have hh := Option.some_inj.mp heq.2
    subst n
    iright; iright; iframe Hlent; iintro Hlent
    iright; iframe He Hw Hrest; iright; iexists nm; iunfold latePub; iframe Hn Hlent
  icases Hr with (⟨%nm',%D,#Hn',#HD,%hd,Hcr⟩ | Hd)
  rotate_left
  · ileft; iexact Hd
  iright; ileft
  isplitl [He HL Hrest]
  · iright; iframe He HL Hrest
  · iframe Hw
    iunfold latePub at Hn Hn'
    icombine Hn Hn' gives %heq
    have hh := Option.some_inj.mp heq.2
    subst nm'
    iexists D; iframe HD Hcr; ipureintro; exact hd

private theorem revision_unpublished (γr : ReadNames) (lw : GName) (π : ApplyPhys) (s : ApplyState) :
    dghostVar (GF := GF) lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
      (writeLink (revisionLink γr lw)).IL π s ⊢ False := by
  simp only [writeLink, revisionLink]
  iintro ⟨Hw, (⟨Hsrv,-⟩ | ⟨%nm,Hp,-⟩),-⟩
  · iapply srvLink_unpublished γr.raft.raft lw π s $$ [$Hw $Hsrv]
  iunfold latePub at Hp
  icombine Hw Hp gives %Hc
  exact absurd Hc.2 (by simp)

/-- At publication the opening index identifies the initial last write.
Apply keeps half of its revision right. The link gets the other half at
the very prefix used for the mirror and claim. -/
theorem crPublishAtQ (E : CoPset) (hE : ↑applyN ⊆ E)
    (γA : ApplyNames) (q : Qp) (Rw : TRow GF) (lw : GName)
    (γr : ReadNames) (k0 : Nat) (γi : GName) (γs : KVSNames)
    (s : ApplyState) (A : List EntryModel) (pd : Option (List mvcc.Change))
    (h0 : γr.raft.ai0 = W64 0) (he : s.eff = s.p)
    (hA : uint.Z s.p = uint.Z γr.raft.ai0 + A.length) :
    inv applyN (consInv (GF := GF) γA Rw (crLink γr lw k0 γi)) ∗
      dghostVar lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
      dghostVar γi (DFrac.own (1 : Qp).half) false ∗ applyThreadQ γA q s ∗ bootEnded γA ∗
      ghostVar γs.st (1 : Qp).half.half.half (kvModel γr.kv A, pd) ∗ srvRLogLb γr.raft A ∗
      dghostVar γA.ph.ck (DFrac.own lpQ) (kvClaim γr.kv A) ∗
      lastWriteHalf γA.ph.q γA.ph.m0.1 ∗ crOwn γs (crevOf γr.kv A) ⊢
      |={E}=> ∃ nm : SrvLate, latePub lw nm ∗
        ⌜nm.γs = γs ∧ nm.γk = γr.kv ∧ nm.pre = γr.raft.pre ∧ nm.ai0 = γr.raft.ai0⌝ ∗
        lendHalf lw false ∗ unbumpWit lw ∗ dghostVar γi DFrac.discard true ∗ applyThreadQ γA q s ∗
        ghostVar γs.cr (1 : Qp).half.half.half (crevOf γr.kv A) := by
  let nm0 : SrvLate := ⟨γs, γr.kv, γr.raft.pre, γr.raft.ai0, lw, lw, lw, lw⟩
  let R := iprop(lastWriteHalf γA.ph.q γA.ph.m0.1 ∗ srvRLogLb γr.raft A ∗
    ghostVar (GF := GF) γs.cr (1 : Qp).half.half.half (crevOf γr.kv A))
  have hstart : ∀ nm : SrvLate, nm.γs = γs → s.p = γA.ph.m0.1 →
      latePub lw nm ∗ (srvLink γr.raft.raft lw).IL γA.ph s ∗ R ⊢
      (writeLink (revisionLink γr lw)).IL γA.ph s := by
    intro nm hnm hp
    simp only [writeLink, revisionLink, R]
    iintro ⟨#Hp,HL,Hlast,#HA,Hcr⟩
    isplitr [Hlast]
    · ileft; iframe HL
      ileft; iexists nm,A
      rw [hnm]; iframe Hp HA Hcr
      ipureintro; exact hA
    rw [he, hp]; iexact Hlast
  iintro ⟨#Hi,Hw,Hk,Hst,#He,Hm,#HA,Hck,Hlast,Hcr⟩
  iunfold crOwn at Hcr
  ihave ⟨Ht,Hb⟩ := (ghostVar_split_half γs.cr (1 : Qp).half.half (crevOf γr.kv A)).1 $$ Hcr
  imod writerLink_publish_withQ E hE γA q Rw γr.raft.raft lw γr k0 γi nm0 s A pd rfl h0 he hA
    (writeLink (revisionLink γr lw)) R rfl (revision_unpublished γr lw γA.ph s) hstart
    $$ [Hw Hk Hst Hm Hck Hlast Hb] with ⟨%nm,#Hp,%hn,Hl,Hu,#Hinst,Hst⟩
  · unfold R; isimp only [crLink] at Hi
    iframe Hi Hw Hk Hst He Hm HA Hck Hlast Hb
  imodintro; iexists nm; iframe Hp Hl Hu Hinst Hst Ht
  ipureintro; exact hn

theorem crPublishQ (γA : ApplyNames) (q : Qp) (Rw : TRow GF) (lw : GName)
    (γr : ReadNames) (k0 : Nat) (γi : GName) (γs : KVSNames)
    (s : ApplyState) (A : List EntryModel) (pd : Option (List mvcc.Change))
    (h0 : γr.raft.ai0 = W64 0) (he : s.eff = s.p)
    (hA : uint.Z s.p = uint.Z γr.raft.ai0 + A.length) :
    inv applyN (consInv (GF := GF) γA Rw (crLink γr lw k0 γi)) ∗
      dghostVar lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
      dghostVar γi (DFrac.own (1 : Qp).half) false ∗ applyThreadQ γA q s ∗ bootEnded γA ∗
      ghostVar γs.st (1 : Qp).half.half.half (kvModel γr.kv A, pd) ∗ srvRLogLb γr.raft A ∗
      dghostVar γA.ph.ck (DFrac.own lpQ) (kvClaim γr.kv A) ∗
      lastWriteHalf γA.ph.q γA.ph.m0.1 ∗ crOwn γs (crevOf γr.kv A) ⊢
      |={⊤}=> ∃ nm : SrvLate, latePub lw nm ∗
        ⌜nm.γs = γs ∧ nm.γk = γr.kv ∧ nm.pre = γr.raft.pre ∧ nm.ai0 = γr.raft.ai0⌝ ∗
        lendHalf lw false ∗ unbumpWit lw ∗ dghostVar γi DFrac.discard true ∗ applyThreadQ γA q s ∗
        ghostVar γs.cr (1 : Qp).half.half.half (crevOf γr.kv A) :=
  crPublishAtQ ⊤ CoPset.subseteq_top γA q Rw lw γr k0 γi γs s A pd h0 he hA

/-- Before publication, the boot token rules out both the ordinary link
and the loan to Restore. Initializing the effective index uses neither share. -/
theorem crEffRaiseShares (γA : ApplyNames) (q qw : Qp) (γw : GName)
    (γr : ReadNames) (k0 : Nat) (γi : GName) (s : ApplyState) (e : w64)
    (hp : s.pending = false) (he : uint.Z e ≤ uint.Z (ciEff γA s.k)) :
    inv applyN (consInv (GF := GF) γA TRow.triv (crLink γr γw k0 γi)) ∗
      dghostVar γw (DFrac.own qw) (none : Option SrvLate) ∗ applyThreadQ γA q s ⊢
      |={⊤}=> dghostVar γw (DFrac.own qw) (none : Option SrvLate) ∗
        applyThreadQ γA q { s with eff := e } := by
  refine srvLink_effRaise_atShares γA q qw γw (crLink γr γw k0 γi) ?_ s e hp he
  intro π t
  simp only [crLink, writerLink, writeLink, revisionLink, srvLink_IL]
  iintro ⟨Hw, ⟨(⟨⟨%nm, Hp, -⟩, -⟩ | ⟨%nm, Hp, -⟩), -⟩, -⟩
  all_goals
    iunfold latePub at Hp
    icombine Hw Hp gives %Hc
    exact absurd Hc.2 (by simp)

theorem crEffRaiseQ (γA : ApplyNames) (q : Qp) (γw : GName)
    (γr : ReadNames) (k0 : Nat) (γi : GName) (s : ApplyState) (e : w64)
    (hp : s.pending = false) (he : uint.Z e ≤ uint.Z (ciEff γA s.k)) :
    inv applyN (consInv (GF := GF) γA TRow.triv (crLink γr γw k0 γi)) ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThreadQ γA q s ⊢
      |={⊤}=> dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
        applyThreadQ γA q { s with eff := e } :=
  crEffRaiseShares γA q (1 : Qp).half γw γr k0 γi s e hp he

/-- Loading the cached index preserves the last physical write and the
compaction revision, including while Restore holds the mirror. -/
theorem crMoveK (γA : ApplyNames) (γw : GName) (γr : ReadNames) (k0 : Nat) (γl : GName) :
    lkMoveK γA (crLink (GF := GF) γr γw k0 γl) iprop(True) := by
  apply lkMoveK_of_IL
  intro π s k
  simp only [crLink, writerLink, writeLink, revisionLink]
  iintro ⟨⟨Hr,Hlast⟩,Hi⟩
  iframe Hlast
  isplitl [Hr]
  · icases Hr with (⟨Hs,Hrev⟩ | ⟨%nm,#Hp,Hlt⟩)
    · ileft; iframe Hrev
      iapply srvLink_IL_mono γr.raft.raft γw (π := π) s { s with k := k } rfl
        (fun _ h => h) (fun _ h => h) (fun h => h) (fun h => h) $$ Hs
    iright; iexists nm; iframe Hp
    iapply lentAt_mono nm s {s with k := k} (fun h => h) $$ Hlt
  iunfold restLinkAt at Hi
  iunfold restLinkAt
  icases Hi with ⟨%e, %he, #Hmeta, Hi⟩
  iexists e
  isplitr
  · ipureintro; exact he
  isplitr; · iexact Hmeta
  iapply il_k γr k0 π.ls {s with eff := e} {s with eff := e, k := k} rfl rfl rfl $$ Hi

/-- Starting a write only marks it pending. The hook lends the revision
later, when it has the witness needed to recover the link. -/
theorem crStepHook (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (s : ApplyState) (i : w64) (hp : s.pending = false) :
    lendRead (GF := GF) lw false ∗ consLk γ (crLink γr lw k0 γil) s ⊢
      |==> (lendRead lw false ∗ consLk γ (crLink γr lw k0 γil) { s with k := i, pending := true }) := by
  iintro ⟨Hh,HL⟩
  iunfold lendRead at Hh
  icases Hh with ⟨%nm,#Hp,Hf⟩
  icases crPeek γ γr lw k0 γil s nm $$ [$Hp $HL] with (⟨%h,-⟩ | ⟨HL,Hlast,%A,#HA,%ha,Hcr⟩ | ⟨Hlent,-⟩)
  · simp [hp] at h
  rotate_left
  · iunfold lentAt at Hlent
    icases Hlent with ⟨-,Ht⟩
    iexfalso; icombine Hf Ht gives %hc; exact absurd hc.2 (by decide)
  imod lkStepR_writer_hook γ γr.raft.raft lw γr k0 γil s i hp $$ [Hf HL] with ⟨Hh,HL⟩
  · iframe HL; iunfold lendRead; iexists nm; iframe Hp Hf
  imodintro; iframe Hh
  iapply revPut γ γr lw k0 γil {s with k := i, pending := true} nm A ha
  iframe Hp HA HL Hlast; ileft; iexact Hcr

/-- Only the incoming backend supplies a last-write half for the new link.
The revision and MVCC mirror stay with Restore until the new image is installed. -/
private theorem crSuspend (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (s : ApplyState) (nm : SrvLate) (n : Nat) :
    lentOut lw nm n ∗ lastWriteHalf γ.ph.q s.eff ∗ consLk (GF := GF) γ (writerLink (srvLink γr.raft.raft lw) γr k0 γil) s ⊢
    lentOut lw nm n ∗ consLk γ (crLink γr lw k0 γil) s := by
  iintro ⟨Ho,Hlast,HL⟩
  iunfold lentOut at Ho
  icases Ho with ⟨#Hp,Hn,Hb,Ht⟩
  icases writerLink_opened γ γr lw k0 γil s nm $$ [$Hp $HL] with ⟨HL,Hrest⟩

  iunfold consLk at HL
  icases HL with (⟨HB,-⟩ | ⟨#He,HI⟩)
  · iexfalso; iapply srvLink_B_pub γr.raft.raft lw nm $$ [$Hp $HB]
  icases srvLink_open γ γr.raft.raft lw nm s $$ [HI] with ⟨HI,-⟩
  · iframe Hp; iunfold consLk; iright; iframe He HI
  icases HI with (⟨-,Hf,-⟩ | Hlent)
  · iexfalso; icombine Hf Ht gives %hc; exact absurd hc.2 (by decide)
  isplitl [Hn Hb Ht]
  · iunfold lentOut; iframe Hp Hn Hb Ht
  simp only [consLk, crLink, writerLink, writeLink, revisionLink]
  iright; iframe Hlast Hrest; isplitr
  · iexact He
  iright; iexists nm; iframe Hp Hlent

/-- The swap hands the old backend's revision to Restore. It installs the
incoming last-write half at the image index, with the mirror on loan. -/
theorem crSwap (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (π : ApplyPhys) (s s' : ApplyState) (A : List EntryModel)
    (h0 : γr.raft.ai0 = W64 0) (hps : s'.pending = false)
    (he : s'.eff = s'.p) (hp : s'.p = π.m0.1)
    (hA : uint.Z s'.p = uint.Z γr.raft.ai0 + A.length) :
    lendHalf lw false ∗ unbumpWit lw ∗ lsOwn π ∗ lastWriteHalf π.q π.m0.1 ∗
      srvRLogLb γr.raft A ∗ consLk (GF := GF) γ (crLink γr lw k0 γil) s ⊢
      |==> (consLk (γ.withPh π) (crLink γr lw k0 γil) s' ∗ unbumpWit lw ∗
        ∃ (nm : SrvLate) (v : mvcc.Log × Option (List mvcc.Change)) (c : Int),
          ghostVar nm.γs.st (1 : Qp).half.half.half v ∗ lentOut lw nm (uint.nat s.p) ∗
          ghostVar nm.γs.cr (1 : Qp).half.half.half c ∗ lpSlotN γr.raft.raft nm γ.ph s) := by
  iintro ⟨Hh,Hu,Hls,Hin,#HA,HL⟩
  iunfold lendHalf at Hh
  icases Hh with ⟨%nm,#Hp,Hf⟩
  icases crPeek γ γr lw k0 γil s nm $$ [$Hp $HL] with (⟨-,Hu'⟩ | ⟨HL,-,%D,-,-,Hcr⟩ | ⟨Hlent,-⟩)
  · iexfalso
    iunfold unbumpWit at Hu Hu'
    icases Hu with ⟨%n,#Hpn,Hu⟩
    icases Hu' with ⟨%n',#Hpn',Hu'⟩
    iunfold latePub at Hpn Hpn'
    icombine Hpn Hpn' gives %heq
    have h := Option.some_inj.mp heq.2
    subst n'
    iapply token_exclusive n.γu $$ Hu Hu'
  rotate_left
  · iunfold lentAt at Hlent
    icases Hlent with ⟨-,Ht⟩
    iexfalso; icombine Hf Ht gives %hc; exact absurd hc.2 (by decide)
  ihave Hh : lendHalf (GF := GF) lw false $$ [Hf]
  · iunfold lendHalf; iexists nm; iframe Hp Hf
  imod (snapLink_writer γr lw k0 γil).swap γ π s s' A h0 hps he hp hA
    $$ [$Hh $Hu $Hls $HA $HL] with ⟨Hu,HL,%nm',%v,Hm,Ho,Hslot⟩
  icases crSuspend (γ.withPh π) γr lw k0 γil s' nm' (uint.nat s.p) $$ [Ho Hin HL] with ⟨Ho,HL⟩
  · rw [he,hp]; iframe Ho Hin HL
  iunfold lentOut at Ho
  icases Ho with ⟨#Hp',Ho⟩
  iunfold latePub at Hp Hp'
  icombine Hp Hp' gives %heq
  have hh := Option.some_inj.mp heq.2
  subst nm'
  imodintro; iframe Hu HL
  iexists nm,v,(crevOf γr.kv D)
  iframe Hm Hcr Hslot; iunfold lentOut; iunfold latePub; iframe Hp Ho

/-- Restore leaves the incoming last-write half in place. It splits the
restored revision right between the link and Apply. -/
theorem crRestore (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (nm : SrvLate) (n : Nat) (s : ApplyState) (A : List EntryModel) (pd : Option (List mvcc.Change))
    (hbase : γr.raft = lateRN γr.raft.raft nm) (hn : n ≤ uint.nat s.p)
    (hok : ixLinkOk s (uint.Z nm.ai0 + A.length)) (he : s.eff = s.p)
    (ha : uint.Z s.p = uint.Z γr.raft.ai0 + A.length) :
    lentOut lw nm n ∗ ghostVar nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk A, pd) ∗
      srvRLogLb γr.raft A ∗ crOwn nm.γs (crevOf γr.kv A) ∗ lpSlotN γr.raft.raft nm γ.ph s ∗
      consLk (GF := GF) γ (crLink γr lw k0 γil) s ⊢
      |==> (consLk γ (crLink γr lw k0 γil) s ∗ lendHalf lw false ∗
        ghostVar nm.γs.cr (1 : Qp).half.half.half (crevOf γr.kv A)) := by
  iintro ⟨Ho,Hm,#HA,Hcr,Hslot,HL⟩
  iunfold crOwn at Hcr
  ihave ⟨Hcr,Ht⟩ := (ghostVar_split_half nm.γs.cr (1 : Qp).half.half (crevOf γr.kv A)).1 $$ Hcr
  iunfold lentOut at Ho
  icases Ho with ⟨#Hp,Ho⟩
  isimp only [consLk,crLink,writerLink,writeLink,revisionLink] at HL
  icases HL with (⟨⟨HB,-⟩,-⟩ | ⟨#He,⟨HI,Hlast⟩,Hrest⟩)
  · iexfalso; iapply srvLink_B_pub γr.raft.raft lw nm $$ [$Hp $HB]
  ihave HL : consLk (GF := GF) γ (writerLink (srvLink γr.raft.raft lw) γr k0 γil) s $$ [HI Hrest]
  · simp only [consLk,writerLink]
    iright; iframe He Hrest
    icases HI with (⟨Hs,-⟩ | ⟨%nm',#Hp',Hlt⟩)
    · iexact Hs
    rw [srvLink_IL]
    iexists nm'; iframe Hp'; iright; iexact Hlt
  ihave Ho : lentOut (GF := GF) lw nm n $$ [Ho]
  · iunfold lentOut; iframe Hp Ho
  ihave #HA' : srvRLogLb (GF := GF) (lateRN γr.raft.raft nm) A $$ []
  · rw [← hbase]; iexact HA
  imod (snapLink_writer γr lw k0 γil).restore γ nm n s A pd hn hok he $$ [$Ho $Hm $HA' $HL $Hslot] with ⟨HL,Hh⟩
  imodintro; iframe Hh Ht
  iapply revPut γ γr lw k0 γil s nm A ha
  iframe Hp HA HL Hlast; ileft; iexact Hcr

/-- Reassemble the old right before updating the MVCC image. -/
theorem crAssemble (nm : SrvLate) (c d : Int) :
    ghostVar (GF := GF) nm.γs.cr (1 : Qp).half.half.half c ∗
      ghostVar nm.γs.cr (1 : Qp).half.half.half d ⊢
    ⌜c = d⌝ ∗ crOwn nm.γs c := by
  iintro ⟨Ht,Hb⟩
  icombine Ht Hb gives %heq
  obtain ⟨_,rfl⟩ := heq
  isplitr; · ipureintro; rfl
  iunfold crOwn
  iapply (ghostVar_split_half nm.γs.cr (1 : Qp).half.half c).2 $$ [$Ht $Hb]

end Perennial.EtcdGrove.etcd_dist.Skel
