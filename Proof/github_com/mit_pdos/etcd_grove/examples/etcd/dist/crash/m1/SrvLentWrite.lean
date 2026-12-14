/- I-L. A live writer changes the rest view under the apply invariant.
The batch and apply link share the same counter. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ILAgree
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 520000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- I-L. Changing unrelated buckets preserves the registered prefix and its counter. -/
theorem srvPr_congr (γr : ReadNames) (k0 : Nat) (γls : GName)
    (v v' : GMap GoString backend.BktData)
    (h : ∀ n ∈ mvcc.restBuckets, v'.lookup n = v.lookup n) :
    srvPr (GF := GF) γr k0 γls v ⊢ srvPr γr k0 γls v' := by
  unfold srvPr
  iintro ⟨%A, #HA, Hn, %hr⟩
  iexists A
  iframe HA Hn
  ipureintro; exact restImg_congr h hr

/-- I-L. The backend can spend this update whenever the selected part
agrees on the rest buckets. Outside that part the backend gives equality. -/
theorem srvPr_rbUpdS (γr : ReadNames) (k0 : Nat) (γls : GName)
    (sel : GoString → Prop) (bk bk' : GMap GoString backend.BktData)
    (h : ∀ n ∈ mvcc.restBuckets, sel n → bk'.lookup n = bk.lookup n) :
    ⊢ backend.rbUpdS (GF := GF) (srvPr γr k0 γls) sel bk bk' := by
  iunfold backend.rbUpdS
  iintro %v %v' %h0 %h1 %hoff Hp
  imodintro
  iapply srvPr_congr γr k0 γls v v' (fun n hn => by
    by_cases hs : sel n
    · rw [h1 n hs, h0 n hs, h n hn hs]
    exact hoff n hs) $$ Hp

/-- I-L. The key and metadata writes never change the server's rest buckets. -/
theorem srvPr_rbUpdS_key_meta (γr : ReadNames) (k0 : Nat) (γls : GName)
    (bk bk' : GMap GoString backend.BktData) :
    ⊢ backend.rbUpdS (GF := GF) (srvPr γr k0 γls)
      (fun n => n = go!"key" ∨ n = go!"meta") bk bk' := by
  apply srvPr_rbUpdS
  rintro n hn (rfl | rfl)
  · exact False.elim ((by decide : go!"key" ∉ mvcc.restBuckets) hn)
  · exact False.elim ((by decide : go!"meta" ∉ mvcc.restBuckets) hn)

variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The compaction revision and the primary claim are constant from the
last entry with writes through the last processed entry. These metadata
can change even when the KV log and rest buckets stay the same. -/
def batchMetaRows (γr : ReadNames) (eff p : w64) : IProp GF :=
  iprop(□ ∀ A : List EntryModel, ∀ B : List EntryModel, srvRLogLb γr.raft A -∗ srvRLogLb γr.raft B -∗
    ⌜uint.Z eff ≤ uint.Z γr.raft.ai0 + A.length → A.length ≤ B.length →
      uint.Z γr.raft.ai0 + B.length ≤ uint.Z p →
      crevOf γr.kv A = crevOf γr.kv B ∧ kvClaim γr.kv A = kvClaim γr.kv B⌝)

instance batchMetaRows_persistent (γr : ReadNames) (eff p : w64) :
    Persistent (batchMetaRows (GF := GF) γr eff p) := by
  unfold batchMetaRows; infer_instance

instance batchMetaRows_timeless (γr : ReadNames) (eff p : w64) :
    Timeless (batchMetaRows (GF := GF) γr eff p) := by
  unfold batchMetaRows; infer_instance

theorem batchMetaRows_at (γr : ReadNames) (i : w64) : ⊢ batchMetaRows (GF := GF) γr i i := by
  iunfold batchMetaRows
  iintro !> %A %B #HA #HB
  by_cases h : A.length = B.length
  · ihave %he := srvRLogLb_eq_of_len γr A B h $$ [$HA $HB]
    ipureintro; rw [he]; exact fun _ _ _ => ⟨rfl, rfl⟩
  ipureintro; intro _ _ _; omega

/-- A skip advances only p. If a prefix ends at the new p, identify it
with the actual entry and use its no-effect proof once. -/
theorem batchMetaRows_skip (γr : ReadNames) (eff p i : w64) (A : List EntryModel) (m : EntryModel)
    (hi : uint.Z i = uint.Z p + 1) (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hm : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    batchMetaRows (GF := GF) γr eff p ∗ srvRLogLb γr.raft (A ++ [m]) ⊢ batchMetaRows γr eff i := by
  iintro ⟨#Hr, #Hentry⟩
  iunfold batchMetaRows at Hr
  iunfold batchMetaRows
  iintro !> %B %C #HB #HC
  by_cases hc : uint.Z γr.raft.ai0 + C.length = uint.Z i
  · ihave %he := srvRLogLb_eq_of_len γr C (A ++ [m]) (by simp; omega) $$ [$HC $Hentry]
    by_cases hb : B.length = C.length
    · ihave %h := srvRLogLb_eq_of_len γr B C hb $$ [$HB $HC]
      ipureintro; rw [h]; exact fun _ _ _ => ⟨rfl, rfl⟩
    ihave #HA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append _ _) $$ Hentry
    ihave %hr := Hr $$ %B %A HB HA
    ipureintro; intro hlo hle _
    obtain ⟨hc', hp'⟩ := hr hlo (by omega) (by omega)
    rw [he]; exact ⟨hc'.trans hm.1.symm, hp'.trans hm.2.symm⟩
  ihave %hr := Hr $$ %B %C HB HC
  ipureintro; intro hlo hle _
  exact hr hlo hle (by omega)

/-- I-L. The effective index bounds the index of the last rest change from above.
    The original link supplies all intervening equalities, including the boot gap. -/
def restLinkAt (γr : ReadNames) (k0 : Nat) (ls : GName) (s : ApplyState) : IProp GF :=
  iprop(∃ e : w64, ⌜uint.Z e ≤ uint.Z s.eff⌝ ∗ batchMetaRows γr s.eff s.p ∗
    ilLk γr k0 ls {s with eff := e})

instance restLinkAt_timeless (γr : ReadNames) (k0 : Nat) (ls : GName) (s : ApplyState) :
    Timeless (restLinkAt (GF := GF) γr k0 ls s) := by
  unfold restLinkAt; infer_instance

/-- I-L. A rest-changing entry has already raised the counter while holding
the batch lock. Its new interval starts at the entry itself. -/
theorem restLink_done (γr : ReadNames) (k0 : Nat) (ls : GName) (s : ApplyState)
    (c : Nat) (hk : uint.Z s.k = uint.Z s.p + 1) (hc : uint.Z γr.raft.ai0 + c = uint.Z s.k) :
    monoNatLbOwn (GF := GF) ls c ∗ ilReach γr (uint.Z s.k) ∗ restLinkAt γr k0 ls s ⊢
      |==> restLinkAt γr k0 ls ⟨s.k,s.k,s.k,false⟩ := by
  unfold restLinkAt
  iintro ⟨#Hlb, #Hreach, ⟨%e, -, -, Hl⟩⟩
  imod il_done γr k0 ls {s with eff := e} ⟨s.k,s.k,s.k,false⟩ c hk hc rfl rfl
    $$ [$Hlb $Hreach $Hl] with Hl
  imodintro
  iexists s.k
  isplitr
  · ipureintro; exact Int.le_refl _
  isplitr; · iapply batchMetaRows_at
  iexact Hl

/-- I-L. Keep the server link and the writer agreement at the very same
physical generation and apply state. The single consLk owns the boot share. -/
def writerLink (L : TLink GF) (γr : ReadNames) (k0 : Nat) (γb : GName) : TLink GF :=
  ⟨iprop(L.B ∗ (ilTLink γr k0 γb).B),
   fun π s => iprop(L.IL π s ∗ restLinkAt γr k0 π.ls s),
   by infer_instance, fun _ _ => by infer_instance⟩

variable {Rw : TRow GF}

/-- I-L. At a pending write, agree on the physical backend and the apply
state, raise both shares of its counter, and keep the other link unchanged.
The resulting lower bound and reach witness are used at writes_doneR. -/
theorem srvPr_write_of (γ : ApplyNames) (L : TLink GF) (γr : ReadNames) (k0 : Nat) (γb : GName)
    (R : IProp GF) (hB : R ∗ (writerLink L γr k0 γb).B ⊢ False)
    (s : ApplyState) (hp : s.pending = true)
    (C : List EntryModel) (hC : uint.Z γr.raft.ai0 + C.length = uint.Z s.p + 1)
    (v0 v1 : GMap GoString backend.BktData)
    (hW : restImg γr k0 C.dropLast v0 → restImg γr k0 C v1)
    (hW' : restImg γr k0 C v0 → restImg γr k0 C v1) :
    inv applyN (consInv γ Rw (writerLink L γr k0 γb)) ∗ R ∗
      srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft C ∗ applyThread γ s ∗ srvPr γr k0 γ.ph.ls v0 ⊢
    |={⊤}=> applyThread γ s ∗ srvPr γr k0 γ.ph.ls v1 ∗
      ⌜uint.Z s.k = uint.Z s.p + 1⌝ ∗ monoNatLbOwn γ.ph.ls C.length ∗ ilReach γr (uint.Z s.k) := by
  iintro ⟨#Hinv, Hb, #Hlog, #HC, Hst, Hpr⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open γ (writerLink L γr k0 γb) $$ [$Hi $Hcu] with
    ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold flightInv at Hrel
  rw [hp]
  icases Hrel with ⟨Htok, %Hkp, %Hep, %Hlt⟩
  have hk : uint.Z s.k = uint.Z s.p + 1 := by rw [Hkp] at Hlt ⊢; word
  iunfold consLk at HL
  isimp only [writerLink] at HL
  icases HL with (⟨HB, -⟩ | ⟨#He, Hother, Hil⟩)
  · iexfalso
    iapply hB
    iframe Hb
    iExactEq HB
    rfl
  iunfold restLinkAt at Hil
  icases Hil with ⟨%e, %he, #Hmeta, Hil⟩
  imod il_write γr k0 γ.ph.ls {s with eff := e} hp C hC v0 v1 hW hW' $$ [$Hlog $HC $Hpr $Hil] with ⟨Hpr, Hil, #Hlb⟩
  ihave Hil : restLinkAt γr k0 γ.ph.ls s $$ [Hil]
  · iunfold restLinkAt
    iexists e
    iframe Hil Hmeta
    ipureintro; exact he
  imod Hclose $$ [Hci Hr Hk Hs Hm Hw Htok Hfzt Hother Hil] with -
  · inext
    iapply consInv_close γ l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩ (writerLink L γr k0 γb)
    iframe Hci Hr Hir
    isplitl [Hother Hil]
    · iunfold consLk
      iright
      isimp only [writerLink]
      iframe He Hother Hil
    ileft
    iunfold consInvAt
    iframe Hk Hs Hm Hw Hfzt
    iunfold flightInv
    rw [hp]
    dsimp only
    iframe Htok
    ipureintro; exact ⟨Hmk, Hk0, Hw0, Hkp, Hep, Hlt⟩
  imodintro
  iframe Hpr Hlb
  isplitl [Hst Hcu]
  · iunfold applyThread; iframe Hst Hcu
  isplitr
  · ipureintro; exact hk
  iunfold ilReach
  iexists C; iframe HC
  ipureintro; exact hk.trans hC.symm

/-- I-L. The installed flag excludes the boot case of the writer link. -/
theorem srvPr_write (γ : ApplyNames) (L : TLink GF) (γr : ReadNames) (k0 : Nat) (γb : GName)
    (s : ApplyState) (hp : s.pending = true)
    (C : List EntryModel) (hC : uint.Z γr.raft.ai0 + C.length = uint.Z s.p + 1)
    (v0 v1 : GMap GoString backend.BktData)
    (hW : restImg γr k0 C.dropLast v0 → restImg γr k0 C v1)
    (hW' : restImg γr k0 C v0 → restImg γr k0 C v1) :
    inv applyN (consInv γ Rw (writerLink L γr k0 γb)) ∗ dghostVar γb DFrac.discard true ∗
      srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft C ∗ applyThread γ s ∗ srvPr γr k0 γ.ph.ls v0 ⊢
    |={⊤}=> applyThread γ s ∗ srvPr γr k0 γ.ph.ls v1 ∗
      ⌜uint.Z s.k = uint.Z s.p + 1⌝ ∗ monoNatLbOwn γ.ph.ls C.length ∗ ilReach γr (uint.Z s.k) := by
  refine srvPr_write_of γ L γr k0 γb _ ?_ s hp C hC v0 v1 hW hW'
  simp only [writerLink]
  iintro ⟨#Hb, ⟨-, HB⟩⟩
  iapply ilTLink_B_installed γr k0 γb $$ [$Hb $HB]

/-- I-L. Close both links at the end of a pending write. The other link's
output witness rules out its boot arm, so the links always agree on the phase. -/
theorem writerLink_done (γ : ApplyNames) (L : TLink GF) (γr : ReadNames) (k0 : Nat) (γb : GName)
    (s : ApplyState) (c : Nat) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hc : uint.Z γr.raft.ai0 + c = uint.Z s.k)
    (R R' : IProp GF)
    (hL : R ∗ consLk γ L s ⊢ |==> (R' ∗ consLk γ L ⟨s.k,s.k,s.k,false⟩))
    (hB : R' ∗ L.B ⊢ iprop(False)) :
    (iprop(R ∗ dghostVar γb DFrac.discard true ∗ monoNatLbOwn γ.ph.ls c ∗ ilReach γr (uint.Z s.k))) ∗
      consLk γ (writerLink L γr k0 γb) s ⊢
      |==> (R' ∗ consLk γ (writerLink L γr k0 γb) ⟨s.k,s.k,s.k,false⟩) := by
  iintro ⟨⟨HR, #Hb, #Hlb, #Hreach⟩, HL⟩
  iunfold consLk at HL
  isimp only [writerLink] at HL
  icases HL with (⟨⟨-, HB⟩, -⟩ | ⟨#He, Hleft, Hright⟩)
  · iexfalso; iapply ilTLink_B_installed γr k0 γb $$ [$Hb $HB]
  imod hL $$ [HR Hleft] with ⟨HR', HL⟩
  · iframe HR; iunfold consLk; iright; iframe He Hleft
  iunfold consLk at HL
  icases HL with (⟨HB, -⟩ | ⟨-, Hleft⟩)
  · iexfalso; iapply hB $$ [$HR' $HB]
  imod restLink_done γr k0 γ.ph.ls s c hk hc $$ [$Hlb $Hreach $Hright] with Hright
  imodintro
  iframe HR'
  iunfold consLk
  iright
  isimp only [writerLink]
  iframe He Hleft Hright

/-- I-L. The actual server bump closes the pending write with its log
reach and counter bound, returning the unbumped witness and batch token. -/
theorem srvPr_doneBumped (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γb γw : GName)
    (s : ApplyState) (hp : s.pending = true) (c : Nat)
    (hk : uint.Z s.k = uint.Z s.p + 1) (hc : uint.Z γr.raft.ai0 + c = uint.Z s.k)
    -- (2026-12-14) the claim slot's move to `k`, from `Rc`
    (Rc : IProp GF) (hcR : lpAdv γr.raft.raft γw γ.ph (uint.Z s.k) Rc) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γb)) ∗
    applyThread γ s ∗ bumpWit γw ∗ dghostVar γb DFrac.discard true ∗ monoNatLbOwn γ.ph.ls c ∗ ilReach γr (uint.Z s.k) ∗ Rc ⊢
    |={⊤}=> applyThread γ ⟨s.k,s.k,s.k,false⟩ ∗ token γ.pend ∗ unbumpWit γw := by
  have hB : unbumpWit (GF := GF) γw ∗ (srvLink γr.raft.raft γw).B ⊢ iprop(False) := by
    unfold unbumpWit
    iintro ⟨⟨%nm, #Hp, -⟩, HB⟩
    iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB]
  iintro ⟨#Hinv, Hst, Hw, #Hb, #Hlb, #Hreach, HRc⟩
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  imod (writes_doneR (Rw := TRow.triv) γ s hp (writerLink (srvLink γr.raft.raft γw) γr k0 γb)
    (iprop((bumpWit γw ∗ Rc) ∗ dghostVar γb DFrac.discard true ∗ monoNatLbOwn γ.ph.ls c ∗ ilReach γr (uint.Z s.k)))
    iprop(unbumpWit γw ∗ Rc) (writerLink_done γ (srvLink γr.raft.raft γw) γr k0 γb s c hk hc _ _
       (lkStep_srvLink_doneBumped γ γr.raft.raft γw s hk hp Rc hcR)
       (by iintro ⟨⟨Hu, -⟩, HB⟩; iapply hB $$ [$Hu $HB]))) $$ Hinv Ht [Hw HRc] Hst with ⟨Hst, Htok, Hu, -⟩
  · iframe Hw HRc Hb Hlb Hreach
  imodintro; iframe Hst Htok Hu

/-- I-L. The final write of a bumped entry followed by the actual server
close. The lower bound consumed by the close comes from the write. -/
theorem srvPr_write_doneBumped (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γb γw : GName)
    (s : ApplyState) (hp : s.pending = true)
    (C : List EntryModel) (hC : uint.Z γr.raft.ai0 + C.length = uint.Z s.p + 1)
    (v0 v1 : GMap GoString backend.BktData)
    (hW : restImg γr k0 C.dropLast v0 → restImg γr k0 C v1)
    (hW' : restImg γr k0 C v0 → restImg γr k0 C v1)
    (Rc : IProp GF) (hcR : lpAdv γr.raft.raft γw γ.ph (uint.Z s.p + 1) Rc) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γb)) ∗
      dghostVar γb DFrac.discard true ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft C ∗
      applyThread γ s ∗ srvPr γr k0 γ.ph.ls v0 ∗ bumpWit γw ∗ Rc ⊢
    |={⊤}=> applyThread γ ⟨s.k, s.k, s.k, false⟩ ∗ token γ.pend ∗ unbumpWit γw ∗
      srvPr γr k0 γ.ph.ls v1 := by
  iintro ⟨#Hinv, #Hb, #Hlog, #HC, Hst, Hpr, Hw, HRc⟩
  imod srvPr_write (Rw := TRow.triv) γ (srvLink γr.raft.raft γw) γr k0 γb s hp C hC v0 v1 hW hW'
    $$ [$Hinv $Hb $Hlog $HC $Hst $Hpr] with ⟨Hst, Hpr, %hk, #Hlb, #Hr⟩
  imod srvPr_doneBumped γ γr k0 γb γw s hp C.length hk (hC.trans hk.symm) Rc (by rw [hk]; exact hcR)
    $$ [$Hinv $Hst $Hw $Hb $Hlb $Hr $HRc] with ⟨Hst, Htok, Hu⟩
  imodintro
  iframe Hst Htok Hu Hpr

end Perennial.EtcdGrove.etcd_dist.Skel
