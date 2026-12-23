/- I-L. (2026-12-14, #92 7708214152, 7708346369) **The lease-primary write and close at the compaction
writer's link** `crLink`. A lease-primary entry neither compacts (`crevOf_snoc_LP`) nor changes the image, so its
close keeps the revision eighth the link holds at the processed prefix and moves it to the next prefix. It
advances the last real write (`writeLink`'s half, paired with the batch lock's `batchWrites` as at `crClose`) and
moves the claim slot as the installed writer does (`lkStep_srvLink_closeIdK` with `lpAdv_share`). The batch lock's
data family is `tmW lw TMs`: `TMs` with `batchWrites` (`withWrites`), which keeps the claim write's law
(`tmClaimLaw_tmW`). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCompact
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkCloseQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalF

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

/-- A data family with the batch lock's last-write half (`withWrites`, as a family). -/
def tmW (lw : GName) (TMs : TMFam GF) : TMFam GF :=
  fun π γB P Ir Q mm => iprop(TMs π γB P Ir Q mm ∗ batchWrites lw π.q π.m0.1)

theorem tmW_withWrites (γ : ApplyNames) (lw : GName) (TMs : TMFam GF) (γB : BNames) (P : BParams)
    (Ir : IProp GF) (Q : w64 → IProp GF) :
    tmW lw TMs γ.ph γB P Ir Q = withWrites γ lw (TMs γ.ph γB P Ir Q) := rfl

/-- `batchWrites` does not read the data, so it rides through the claim write's rebuild. -/
theorem tmClaimLaw_tmW (lw : GName) (TMs : TMFam GF) (R : IProp GF) (h : tmClaimLaw (GF := GF) TMs R) :
    tmClaimLaw (GF := GF) (tmW lw TMs) R := by
  intro π γB P Ir Q hP b st mm
  unfold tmW
  iintro ⟨#HR, Hlk, HTM, Hbw⟩
  icases h π γB P Ir Q hP b st mm $$ [Hlk HTM] with ⟨Hlk, Hhk, %Hm, HLck, Hrep⟩
  · iframe Hlk HTM; iexact HR
  iframe Hlk Hhk HLck
  isplitr
  · ipureintro; exact Hm
  iintro %S1 Hhk1 %h1 %h2 HLck1
  iframe Hbw
  iapply Hrep $$ %S1 Hhk1 %h1 %h2 HLck1

/-- A decoded lease-primary entry does not move the compaction revision (`dispatchCrev` moves only on a
compaction). -/
theorem crevOf_snoc_LP (γk : KVNames) (A : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hl : apply.dispatchKind rq = .leasePrimary) :
    crevOf γk (A ++ [m]) = crevOf γk A := by
  rw [crevOf_snoc]
  unfold kvCrevEntry
  rw [ite_eq_left ht, ite_eq_right hd, hdec]
  dsimp only
  unfold apply.dispatchCrev
  rw [ite_eq_right]
  rintro ⟨-, hc, -⟩
  rw [hl] at hc
  cases hc

/-- The two unbump witnesses of one publication exclude each other. -/
private theorem unbumpWit_excl (lw : GName) :
    unbumpWit (GF := GF) lw ∗ unbumpWit lw ⊢ False := by
  iintro ⟨Hu, Hu'⟩
  iunfold unbumpWit at Hu Hu'
  icases Hu with ⟨%n,#Hp,Hu⟩
  icases Hu' with ⟨%n',#Hp',Hu'⟩
  iunfold latePub at Hp Hp'
  icombine Hp Hp' gives %heq
  have h := Option.some_inj.mp heq.2
  subst n'
  iapply token_exclusive n.γu $$ Hu Hu'

/-- **The lease-primary claim put at `crLink`** (`NormalLinkOps.lpPut`'s statement): the revision part and the
last-write half set aside (`revExtract`/`revPut`, the entry pending), the installed writer's put. -/
theorem lpPut_crOpt (qo : Option Qp) (γ : ApplyNames) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName) (A : List EntryModel) (m : EntryModel) (st : ApplyState) (c : w64)
    (hpA : uint.Z γr.raft.ai0 + A.length = uint.Z st.p)
    (hcS : kvClaim γr.kv (A ++ [m]) = c + W64 1) (hnw : c + W64 1 ≠ c) :
    iprop(inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ∗ srvLatePub γw γr E ∗
      srvRLogLb γr.raft (A ++ [m])) ⊢ lendRead γw false -∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) c -∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) c -∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } ={⊤}=∗
      lendRead γw false ∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) (c + W64 1) ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) ∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } := by
  iintro ⟨#Hinv, #Hp, #Hb⟩ Hl H1 H2 Hst
  rw [applyThreadOpt_eq_Q]
  imod (consInv_keepQ γ (qo.getD (1 : Qp).half) { st with k := m.index, pending := true } (crLink γr γw k0 γil)
    iprop(lendRead γw false ∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) c ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) c ∗ srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))
    iprop(lendRead γw false ∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) (c + W64 1) ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1)) (by
      iintro ⟨⟨Hl, H1, H2, #Hp, #Hb⟩, HL, Hrel⟩
      ihave #Hq := Hp
      iunfold srvLatePub at Hq
      icases Hq with ⟨%nm, #Hn, -⟩
      ihave #HA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append _ _) $$ Hb
      icases revExtract γ γr γw k0 γil { st with k := m.index, pending := true } nm A rfl (by dsimp only; omega)
        $$ [$Hn $HA $HL] with ⟨HL, Hw, Hr⟩
      icases writerLink_opened γ γr γw k0 γil _ nm $$ [$Hn $HL] with ⟨HL, Hil⟩
      imod (srvLink_lpPut γ γw γr E { st with k := m.index, pending := true } A m c rfl hpA hcS hnw)
        $$ [$Hp $Hb $Hl $H1 $H2 $HL] with ⟨Hl, H1, H2, HL⟩
      ihave HL := writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hn $HL $Hil]
      ihave HL := revPut γ γr γw k0 γil { st with k := m.index, pending := true } nm A (by dsimp only; omega)
        $$ [$Hn $HA $HL $Hw $Hr]
      imodintro; iframe Hl H1 H2 HL Hrel)) $$ Hinv [Hl H1 H2] Hst with ⟨Hst, Hl, H1, H2⟩
  · iframe Hl H1 H2 Hp Hb
  imodintro; iframe Hst Hl H1 H2

/-- **A lease-primary entry's close at `crLink`**: the link's revision eighth moved from the processed prefix `A`
to `A ++ [m]` (`hcr`; the unbump alternative excluded, the thread holding the witness), the last-write half advanced
with the batch lock's (`batchWrites_close`), the claim slot moved with the thread's `⅜` (`lpAdv_share`) and the
rest link as `closeIdLP_writerQ`'s. -/
theorem closeIdLP_crQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A)
    (hcr : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ unbumpWit γw -∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (kvClaim γr.kv (A ++ [m])) -∗
      batchWrites γw γ.ph.q γ.ph.m0.1 -∗ applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (kvClaim γr.kv (A ++ [m])) ∗
      batchWrites γw γ.ph.q γ.ph.m0.1 := by
  iintro #Hinv #Hp #Hlb Hu Hck Hbw Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  have hL : iprop((unbumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗
        dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (kvClaim γr.kv (A ++ [m]))) ∗
        batchWrites γw γ.ph.q γ.ph.m0.1) ∗ consLk γ (crLink γr γw k0 γil) s) ⊢
      |==> (iprop(unbumpWit γw ∗ dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (kvClaim γr.kv (A ++ [m])) ∗
        batchWrites γw γ.ph.q γ.ph.m0.1) ∗
        consLk γ (crLink γr γw k0 γil) { k := s.k, p := s.k, eff := s.k, pending := false }) := by
    iintro ⟨⟨Hu, ⟨#HP, #HB, Hck⟩, Hbw⟩, HL⟩
    ihave #Hq := HP
    iunfold srvLatePub at Hq
    icases Hq with ⟨%nm, #Hn, -⟩
    ihave #HA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append _ _) $$ HB
    icases revExtract γ γr γw k0 γil s nm A hp (by omega) $$ [$Hn $HA $HL] with ⟨HL, Hw, (Hold | ⟨-, Hu'⟩)⟩
    rotate_left
    · iexfalso; iapply unbumpWit_excl γw $$ [$Hu $Hu']
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hn $HL] with ⟨HL, Hil⟩
    imod (lkStep_srvLink_closeIdK γ γr.raft.raft γw _ _ s hk
      (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm)
      (lpAdv_share γw γ.ph γr E (A ++ [m]) apply.claimFrac38 (uint.Z s.k)
        (by simp only [List.length_append, List.length_singleton]; push_cast; omega))) $$ [Hu Hck HL] with ⟨Hu, HR, HL⟩
    · iframe Hu HL Hck HP HB
    icases HR with ⟨-, -, Hck⟩
    have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z s.k := by simp; omega
    ihave #Hreach : ilReach γr (uint.Z s.k) $$ []
    · iunfold ilReach
      iexists (A ++ [m])
      iframe HB
      ipureintro; exact hc.symm
    ihave #Hid : ilIdRow γr k0 (uint.Z s.k) $$ []
    · iunfold ilIdRow
      iintro !> %A' #HA' %ha
      have hl : A'.length = (A ++ [m]).length := by simp; omega
      ihave %he := srvRLogLb_eq_of_len γr A' (A ++ [m]) hl $$ [$HA' $HB]
      ipureintro; rw [he, List.dropLast_concat]; exact hiI
    imod restLink_kv γr k0 γ.ph.ls s hk $$ [$Hid $Hreach $Hil] with Hil
    imod batchWrites_close γw γ.ph.q γ.ph.m0.1 s.eff s.k nm $$ [$Hn $Hbw $Hw] with ⟨Hbw, Hw⟩
    imodintro
    iframe Hu Hck Hbw
    iapply revPut γ γr γw k0 γil ⟨s.k, s.k, s.k, false⟩ nm (A ++ [m]) hc.symm
    iframe Hn HB Hw
    isplitr [Hold]
    · iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hn $HL $Hil]
    ileft; rw [hcr]; iexact Hold
  imod (writes_doneRQ (Rw := TRow.triv) γ q s hp (crLink γr γw k0 γil) _ _ hL) $$ Hinv Ht [Hu Hck Hbw] Hst
    with ⟨Hst, Htok, Hu, Hck, Hbw⟩
  · iframe Hu Hck Hbw Hp Hlb
  imodintro; iframe Hst Htok Hu Hck Hbw

/-- **`lpCl_link`'s close at `crLink`**, in the form that receives the batch lock's data row (#92 7708346369):
the row at `tmW γw TMs` gives its `batchWrites` to `closeIdLP_crQ` and gets it back. -/
theorem lpClose_crRow (qo : Option Qp) (γ : ApplyNames) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName) (TMs : TMFam GF) (dB : mvcc.KBReal)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (c : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (hk : keepsRestE m)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) (hcS : kvClaim γr.kv (A ++ [m]) = c + W64 1)
    (hcr : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A) :
    iprop(inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ∗ srvLatePub γw γr E ∗
      srvRLogLb γr.raft (A ++ [m])) ⊢ ∀ mm, tmW γw TMs γ.ph dB.γB dB.P iprop(True) (fun _ => iprop(True)) mm -∗
      unbumpWit γw -∗ dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) -∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } ={⊤}=∗
      tmW γw TMs γ.ph dB.γB dB.P iprop(True) (fun _ => iprop(True)) mm ∗
      applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗ unbumpWit γw ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) := by
  obtain ⟨-, hi, hlt, -, -⟩ := hpre
  have hk' : uint.Z ({ st with k := m.index, pending := true } : ApplyState).k =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).p + 1 := by
    dsimp only; rw [hi] at hlt ⊢; word
  have hlen' : uint.Z γr.raft.ai0 + A.length + 1 =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).k := by dsimp only; omega
  have hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
    obtain ⟨ht, hd, rq, hdec, h1, h2, h3, h4, h5⟩ := hk
    exact noRestChangeE γr k0 A m rq ht hd hdec ⟨h1, h2, h3, h4, h5⟩
  iintro ⟨#Hinv, #Hp, #Hb⟩ %mm HTM Hu H38 Hst
  unfold tmW
  icases HTM with ⟨HTM, Hbw⟩
  rw [applyThreadOpt_eq_Q, applyThreadOpt_eq_Q]
  rw [← hcS]
  imod (closeIdLP_crQ (qo.getD (1 : Qp).half) γ _ γr γw E k0 γil A m rfl hk' hlen' hid hiI hcr)
    $$ Hinv Hp Hb Hu H38 Hbw Hst with ⟨Hst, Htok, Hu, H38, Hbw⟩
  imodintro; iframe HTM Hbw Hst Htok Hu H38

/-- **`lpCl_link`'s close at `crLink` through an accessor** (#92 7708563141, the form of `writerClusterCr_closeQ`'s
`hTM`): any row `row` that lends `batchWrites` and takes it back (`withWrites_access`, `tmW` by `rfl`). -/
theorem lpClose_crAcc (qo : Option Qp) (γ : ApplyNames) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName) (row : MetaCI → IProp GF)
    (hrow : ∀ mm, row mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ row mm))
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (c : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (hk : keepsRestE m)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) (hcS : kvClaim γr.kv (A ++ [m]) = c + W64 1)
    (hcr : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A) :
    iprop(inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ∗ srvLatePub γw γr E ∗
      srvRLogLb γr.raft (A ++ [m])) ⊢ ∀ mm, row mm -∗
      unbumpWit γw -∗ dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) -∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } ={⊤}=∗
      row mm ∗
      applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗ unbumpWit γw ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) := by
  obtain ⟨-, hi, hlt, -, -⟩ := hpre
  have hk' : uint.Z ({ st with k := m.index, pending := true } : ApplyState).k =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).p + 1 := by
    dsimp only; rw [hi] at hlt ⊢; word
  have hlen' : uint.Z γr.raft.ai0 + A.length + 1 =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).k := by dsimp only; omega
  have hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
    obtain ⟨ht, hd, rq, hdec, h1, h2, h3, h4, h5⟩ := hk
    exact noRestChangeE γr k0 A m rq ht hd hdec ⟨h1, h2, h3, h4, h5⟩
  iintro ⟨#Hinv, #Hp, #Hb⟩ %mm HTM Hu H38 Hst
  icases hrow mm $$ HTM with ⟨Hbw, Hback⟩
  rw [applyThreadOpt_eq_Q, applyThreadOpt_eq_Q]
  rw [← hcS]
  imod (closeIdLP_crQ (qo.getD (1 : Qp).half) γ _ γr γw E k0 γil A m rfl hk' hlen' hid hiI hcr)
    $$ Hinv Hp Hb Hu H38 Hbw Hst with ⟨Hst, Htok, Hu, H38, Hbw⟩
  ihave HTM := Hback $$ Hbw
  imodintro; iframe HTM Hst Htok Hu H38

/-- `tmW`'s row has the accessor (`withWrites`'s). -/
theorem tmW_access (γ : ApplyNames) (lw : GName) (TMs : TMFam GF) (γB : BNames) (P : BParams)
    (Ir : IProp GF) (Q : w64 → IProp GF) (mm : MetaCI) :
    tmW lw TMs γ.ph γB P Ir Q mm ⊢
      batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ tmW lw TMs γ.ph γB P Ir Q mm) := by
  unfold tmW
  iintro ⟨HTM, Hbw⟩
  iframe Hbw
  iintro Hbw
  iframe HTM Hbw

end Perennial.EtcdGrove.etcd_dist.Skel
