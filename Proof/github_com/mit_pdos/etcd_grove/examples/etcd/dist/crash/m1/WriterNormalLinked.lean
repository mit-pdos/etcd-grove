/- I-L. The normal-entry handler at the installed writer and `srvPr`, at the Stage 1 names (`stageNames`), on every arm
(zeldovich-4's applyNormal lead, 2026-12-13/14): the replay, an entry with no data, and with `v3` the requests that
leave the rest image alone, through codex-1's `hookClose_writer_unchanged` (#92 7684963952), and a cluster save,
through `writerCluster_close` (D67 lead 24's `cc`, #92 7684984760; its `PrB` by codex-1's `srvBeHooked_prB`); the
combined writer also handles admin entries, grants, and both outcomes of the lease claim check. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterGrantLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterRevokeEntryLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterRevokeSkipLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterAdminOpsLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchPhysical
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCluster
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClosesQ
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClaimRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSkipCr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterKVcloseCr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterLPCr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClusterCr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkCloseQ

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open etcd_dist.Skel

private theorem batchMeta_nodata (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (ht : m.typ = W32 0) (hd : m.data = []) :
    crevOf γk (A ++ [m]) = crevOf γk A ∧ kvClaim γk (A ++ [m]) = kvClaim γk A := by
  constructor
  · rw [crevOf_snoc]; unfold kvCrevEntry; rw [ite_eq_left ht, ite_eq_left hd]
  · rw [kvClaim_snoc]; unfold claimStep; rw [ite_eq_right (fun h => h.2.1 hd)]

private theorem batchMeta_cluster (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .clusterVersionSet ∨ apply.dispatchKind rq = .clusterMemberAttrSet) :
    crevOf γk (A ++ [m]) = crevOf γk A ∧ kvClaim γk (A ++ [m]) = kvClaim γk A := by
  constructor
  · rw [crevOf_snoc]; unfold kvCrevEntry
    rw [ite_eq_left ht, ite_eq_right hd, hdec]
    exact apply.dispatchCrev_nonCmp _ _ _ _ (by rcases hk with h | h <;> rw [h] <;> decide)
  · rw [kvClaim_snoc]; unfold claimStep
    split
    · rcases hk with h | h <;> simp [hdec, h]
    · rfl

/-- I-L. An empty normal entry's skip at the installed writer: both models unchanged (`kvModel_snoc_nonwrite`,
`ilModel_nodata`), `skip_done_writer`. -/
theorem skip_nodata_writer (γil : GName) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName)
    (E : apply.AEnv GF) (k0 : Nat) (A : List EntryModel) (m : EntryModel) (hp : s.pending = false)
    (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i) (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (ht : m.typ = W32 0) (hd : m.data = []) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢
      srvLatePub γw γr E -∗ srvRLogLb γr.raft (A ++ [m]) -∗ applyThread γ s ={⊤}=∗ applyThread γ { s with p := i } :=
  skip_done_writer γ s i γr γw E k0 γil A m hp hi hlt hlen (kvModel_snoc_nonwrite γr.kv A m (Or.inl hd)) (batchMeta_nodata γr.kv A m ht hd)
    (ilModel_nodata γr k0 A m ht hd)

/-- I-L. The writer link reads the published prefix's lower bound as the server link does (`writerLink_opened`,
`srvLink_lb`): `srvNxT_entry_at`'s `hread` (as in `writerCluster_pre`). -/
theorem writerLink_lbRead (γil : GName) (γ : ApplyNames) (γr : ReadNames) (γw : GName) (k0 : Nat) (st : ApplyState)
    (nm : SrvLate) :
    latePub γw nm ∗ lendRead γw false ∗ consLk γ (writerLink (srvLink (GF := GF) γr.raft.raft γw) γr k0 γil) st ⊢
      lendRead γw false ∗ consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) st ∗
        monoNatLbOwn nm.γp (uint.nat st.p) := by
  iintro ⟨#Hp, Hlh, HL⟩
  icases writerLink_opened γ γr γw k0 γil st nm $$ [$Hp $HL] with ⟨HL, Hil⟩
  icases srvLink_lb γ γr.raft.raft γw st nm $$ [$Hp $Hlh $HL] with ⟨Hlh, HL, #Hlb⟩
  iframe Hlh Hlb
  iapply writerLink_close_opened γ γr γw k0 γil st nm $$ [$Hp $HL $Hil]

/-- I-L. An entry that leaves the rest image alone by dispatch (`keepsRestE`) leaves the writer's image alone
(`noRestChange`). -/
theorem ilModel_keepsRestE (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel) (hk : keepsRestE m) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  obtain ⟨ht, hd, rq, hdec, h1, h2, h3, h4, h5⟩ := hk
  exact noRestChangeE γr k0 A m rq ht hd hdec ⟨h1, h2, h3, h4, h5⟩

/-- (2026-12-14, #92 7705547907) **The lease-primary claim put at the installed writer's link**: `srvLink_lpPut`
inside the writer link (the rest link untouched; the state does not move). -/
theorem lpPut_writerOpt (qo : Option Qp) (γ : ApplyNames) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName) (A : List EntryModel) (m : EntryModel) (st : ApplyState) (c : w64)
    (hpA : uint.Z γr.raft.ai0 + A.length = uint.Z st.p)
    (hcS : kvClaim γr.kv (A ++ [m]) = c + W64 1) (hnw : c + W64 1 ≠ c) :
    iprop(inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ∗ srvLatePub γw γr E ∗
      srvRLogLb γr.raft (A ++ [m])) ⊢ lendRead γw false -∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) c -∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) c -∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } ={⊤}=∗
      lendRead γw false ∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) (c + W64 1) ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) ∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } := by
  iintro ⟨#Hinv, #Hp, #Hb⟩ Hl H1 H2 Hst
  rw [applyThreadOpt_eq_Q]
  imod (consInv_keepQ γ (qo.getD (1 : Qp).half) { st with k := m.index, pending := true } (writerLink (srvLink γr.raft.raft γw) γr k0 γil)
    iprop(lendRead γw false ∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) c ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) c ∗ srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))
    iprop(lendRead γw false ∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) (c + W64 1) ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1)) (by
      iintro ⟨⟨Hl, H1, H2, #Hp, #Hb⟩, HL, Hrel⟩
      ihave #Hq := Hp
      iunfold srvLatePub at Hq
      icases Hq with ⟨%nm, #Hn, -⟩
      icases writerLink_opened γ γr γw k0 γil _ nm $$ [$Hn $HL] with ⟨HL, Hil⟩
      imod (srvLink_lpPut γ γw γr E { st with k := m.index, pending := true } A m c rfl hpA hcS hnw)
        $$ [$Hp $Hb $Hl $H1 $H2 $HL] with ⟨Hl, H1, H2, HL⟩
      ihave HL := writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hn $HL $Hil]
      imodintro; iframe Hl H1 H2 HL Hrel)) $$ Hinv [Hl H1 H2] Hst with ⟨Hst, Hl, H1, H2⟩
  · iframe Hl H1 H2 Hp Hb
  imodintro; iframe Hst Hl H1 H2

/-- (2026-12-14, #92 7705547907) **A lease-primary entry's close at the installed writer's link**, the thread's `⅜`
of the claim kept (`lkStep_srvLink_closeIdK` with `lpAdv_share`), the rest link moved as `closeRestSameQ`'s. -/
theorem closeIdLP_writerQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ unbumpWit γw -∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (kvClaim γr.kv (A ++ [m])) -∗ applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (kvClaim γr.kv (A ++ [m])) := by
  iintro #Hinv #Hp #Hlb Hu Hck Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  have hL : iprop(unbumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗
        dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (kvClaim γr.kv (A ++ [m]))) ∗
        (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))) ∗ consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) s ⊢
      |==> (iprop(unbumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗
        dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (kvClaim γr.kv (A ++ [m])))) ∗
        consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) { k := s.k, p := s.k, eff := s.k, pending := false }) := by
    iintro ⟨⟨Hu, HR, #HP, #HB⟩, HL⟩
    ihave #Hq := HP
    iunfold srvLatePub at Hq
    icases Hq with ⟨%nm, #Hn, -⟩
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hn $HL] with ⟨HL, Hil⟩
    imod (lkStep_srvLink_closeIdK γ γr.raft.raft γw _ _ s hk
      (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm)
      (lpAdv_share γw γ.ph γr E (A ++ [m]) apply.claimFrac38 (uint.Z s.k)
        (by simp only [List.length_append, List.length_singleton]; push_cast; omega))) $$ [Hu HR HL] with ⟨Hu, HR, HL⟩
    · iframe Hu HR HL HP HB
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
    imodintro
    iframe Hu HR
    iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hn $HL $Hil]
  imod (writes_doneRQ (Rw := TRow.triv) γ q s hp (writerLink (srvLink γr.raft.raft γw) γr k0 γil) _ _ hL) $$ Hinv Ht [Hu Hck] Hst
    with ⟨Hst, Htok, Hu, -, -, Hck⟩
  · iframe Hu Hp Hlb Hck
  imodintro; iframe Hst Htok Hu Hck

/-- (2026-12-14) `closeIdLP_writerQ` in `NormalLinkOps.lpClose`'s form. -/
theorem lpClose_writerOpt (qo : Option Qp) (γ : ApplyNames) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName) (A : List EntryModel) (m : EntryModel) (st : ApplyState) (c : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (hk : keepsRestE m)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) (hcS : kvClaim γr.kv (A ++ [m]) = c + W64 1) :
    iprop(inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ∗ srvLatePub γw γr E ∗
      srvRLogLb γr.raft (A ++ [m])) ⊢ unbumpWit γw -∗ dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) -∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } ={⊤}=∗
      applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗ unbumpWit γw ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) := by
  obtain ⟨-, hi, hlt, -, -⟩ := hpre
  have hk' : uint.Z ({ st with k := m.index, pending := true } : ApplyState).k =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).p + 1 := by
    dsimp only; rw [hi] at hlt ⊢; word
  have hlen' : uint.Z γr.raft.ai0 + A.length + 1 =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).k := by dsimp only; omega
  iintro ⟨#Hinv, #Hp, #Hb⟩ Hu H38 Hst
  rw [applyThreadOpt_eq_Q, applyThreadOpt_eq_Q]
  rw [← hcS]
  iapply (closeIdLP_writerQ (qo.getD (1 : Qp).half) γ _ γr γw E k0 γil A m rfl hk' hlen' hid
    (ilModel_keepsRestE γr k0 A m hk)) $$ Hinv Hp Hb Hu H38 Hst

/-- I-L. **The installed writer's normal-entry steps** (`NormalLinkOps`): the target read through `writerLink_lbRead`,
the skip `skip_done_writer` and the close `hookClose_writer_unchanged` (codex-1), at the image identity
`ilModel_keepsRestE`. -/
theorem writerNormalOps (γil : GName) :
    NormalLinkOps (GF := GF) (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) where
  move γ γr k0 lw := lkMoveK_writer γ γr.raft.raft lw γr k0 γil
  nxT γ st γr γw E k0 A m hlen hi hlt :=
    srvNxT_entry_at γ st γr γw E A m hlen hi hlt _ (writerLink_lbRead γil γ γr γw k0 st)
  skip γ s i γr γw E k0 A m hp hi hlt hlen hk hid hmeta :=
    skip_done_writer γ s i γr γw E k0 γil A m hp hi hlt hlen hid hmeta (ilModel_keepsRestE γr k0 A m hk)
  close := fun γ TM γr γw E k0 A m st ci b rt hlen hpre {_ _ _ _ _ _} hk hid hcl _ _ =>
    hookClose_writer_unchanged k0 γil γ TM γr γw E A m st ci b rt hlen hpre (ilModel_keepsRestE γr k0 A m hk) hid hcl
  lpPut γ γr γw E k0 A m st c hpA hcS hnw := lpPut_writerOpt _ γ γr γw E k0 γil A m st c hpA hcS hnw
  lpClose γ γr γw E k0 A m st c hlen hpre hk hid hcS _ _ _ :=
    lpClose_frameRow (lpClose_writerOpt _ γ γr γw E k0 γil A m st c hlen hpre hk hid hcS)

/-- I-L. A cluster save that changed no bucket of the rest image (`hbk`) leaves the writer's image alone: the leases and
the auth state are a cluster save's to keep (`cluster_nonwrite`), the buckets `hbk`'s. -/
theorem ilModel_cluster_noEff (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .clusterVersionSet ∨ apply.dispatchKind rq = .clusterMemberAttrSet)
    (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hbk : (apply.restAfter rq true (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))).bk =
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  have hnon : ∀ q, apply.irrDecode m.data = some q → ¬ writeKind (apply.dispatchKind q) := by
    intro q heq
    have he := Option.some.inj (heq.symm.trans hdec)
    subst q
    exact cluster_nonwrite rq hk
  have hau (c : w64) (ch : apply.Chain) (s : OnState) : (kvEntryOn c ch s m).1 = s.1 := by
    apply kvEntryOn_fst_of_not_adm
    rintro ⟨-, -, q, hq, -, h, -⟩
    have eq := Option.some.inj (hq.symm.trans hdec)
    subst q
    rcases hk with hkind | hkind <;> simp [hkind, adminDispatchKind] at h
  have hlease : kvLeases γr.kv ((γr.raft.pre ++ A) ++ [m]) = kvLeases γr.kv (γr.raft.pre ++ A) :=
    kvLeases_snoc_nonwrite _ _ m (.inr (.inr hnon))
  unfold ilModel
  rw [← List.append_assoc, hlease, restModelAt_append, restEntry_normal _ m rq _ ht hd hdec, decide_eq_true hv, hbk]
  simp only [srvImgModelOn, kvRaftOfOn_snoc, hau]

/-- I-L. (D67 lead 24) **The installed writer's cluster save** (`NormalClusterOps`): the close `writerCluster_close`,
and the skip of a save that changed nothing, `skip_done_writer` at `ilModel_cluster_noEff`. -/
theorem writerClusterOps (γil : GName) :
    NormalClusterOps (GF := GF) (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil)
      (fun γr k0 ls => srvPr γr k0 ls) where
  close γ TM γr γw E k0 A m st ci b rt hlen hpre rq ht hd hdec hk hv d f ids _ _ :=
    writerCluster_close γ TM γr γw E k0 γil A m st ci b rt hlen hpre rq ht hd hdec hk hv d f ids
  skip γ s i γr γw E k0 A m rq hp hi hlt hlen ht hd hdec hk hv hbk hid _ := by
    iintro #Hinv #Hp - #Hlb Hst
    iapply skip_done_writer γ s i γr γw E k0 γil A m hp hi hlt hlen hid (batchMeta_cluster γr.kv A m rq ht hd hdec hk)
      (ilModel_cluster_noEff γr k0 A m rq ht hd hdec hk hv hbk) $$ Hinv Hp Hlb Hst

/-- I-L. **The installed writer's normal-entry steps pinned at `γr.raft.raft.boot.length`**. -/
theorem writerNormalOpsBoot (γil : GName) :
    NormalLinkOps (GF := GF) (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil) where
  move γ γr _ lw := lkMoveK_writer γ γr.raft.raft lw γr γr.raft.raft.boot.length γil
  nxT γ st γr γw E _ A m hlen hi hlt :=
    srvNxT_entry_at γ st γr γw E A m hlen hi hlt _ (writerLink_lbRead γil γ γr γw γr.raft.raft.boot.length st)
  skip γ s i γr γw E _ A m hp hi hlt hlen hk hid hmeta :=
    skip_done_writer γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid hmeta
      (ilModel_keepsRestE γr γr.raft.raft.boot.length A m hk)
  close := fun γ TM γr γw E _ A m st ci b rt hlen hpre {_ _ _ _ _ _} hk hid hcl _ _ =>
    hookClose_writer_unchanged γr.raft.raft.boot.length γil γ TM γr γw E A m st ci b rt hlen hpre
      (ilModel_keepsRestE γr γr.raft.raft.boot.length A m hk) hid hcl
  lpPut γ γr γw E _ A m st c hpA hcS hnw := lpPut_writerOpt _ γ γr γw E γr.raft.raft.boot.length γil A m st c hpA hcS hnw
  lpClose γ γr γw E _ A m st c hlen hpre hk hid hcS _ _ _ :=
    lpClose_frameRow (lpClose_writerOpt _ γ γr γw E γr.raft.raft.boot.length γil A m st c hlen hpre hk hid hcS)

/-- I-L. Before any normal entry (`m.typ = 0`), the committed prefix `A` is past the boot log (`srvBootPast_normal_inv`
at `k0 := 0`), so `restModelAt_catch_inv` equates the full `RestM` state at `k0` and at `boot.length`. -/
private theorem restModelAt_eq_boot_of_normal (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (ht : m.typ = W32 0) (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
      ⌜restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A) =
        restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ A)⌝ := by
  iintro ⟨#Hlog, #Hlb⟩
  ihave #HlbA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append A [m]) $$ Hlb
  ihave %Hbp := srvBootPast_normal_inv γr.raft 0 A m ht $$ [$Hlog $Hlb]
  ihave #Hlog2 := Hlog
  iunfold srvRaftLogInv at Hlog2
  icases Hlog2 with ⟨-, -, -, -, %Hpre, -⟩
  have hbl : γr.raft.raft.boot.length ≤ A.length := by
    unfold srvBootPast at Hbp; rw [Hpre, List.nil_append] at Hbp; omega
  ihave %hcatch := restModelAt_catch_inv γr k0 A hc0 hbl $$ [$Hlog $HlbA]
  ipureintro
  rw [hcatch, restModelAt_full _ _ _ _ (Nat.le_refl _)]

/-- I-L. **The installed writer's cluster save pinned at `γr.raft.raft.boot.length`**, transporting arbitrary `k0` via
`srvBootPast_normal_inv` (at `k0 := 0`) and `restModelAt_catch_inv`. -/
theorem writerClusterOpsBoot (γil : GName) :
    NormalClusterOps (GF := GF) (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => srvPr γr γr.raft.raft.boot.length ls) where
  close γ TM γr γw E k0 A m st ci b rt hlen hpre rq ht hd hdec hk hv d f ids hc0 _ := by
    iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩
    ihave %hrest := restModelAt_eq_boot_of_normal γr k0 A m ht hc0 $$ [$Hlog $Hlb]
    rw [hrest]
    iapply writerCluster_close γ TM γr γw E γr.raft.raft.boot.length γil A m st ci b rt hlen hpre rq ht hd hdec hk hv
      d f ids $$ [$Hinv $Hp $Hlog $Hlb]
  skip γ s i γr γw E k0 A m rq hp hi hlt hlen ht hd hdec hk hv hbk hid hc0 := by
    iintro #Hinv #Hp #Hlog #Hlb Hst
    ihave %hrest := restModelAt_eq_boot_of_normal γr k0 A m ht hc0 $$ [$Hlog $Hlb]
    rw [hrest] at hbk
    iapply skip_done_writer γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid (batchMeta_cluster γr.kv A m rq ht hd hdec hk)
      (ilModel_cluster_noEff γr γr.raft.raft.boot.length A m rq ht hd hdec hk hv hbk) $$ Hinv Hp Hlb Hst

/-- (zeldovich-4, the qo port) **The installed writer's link operations at any share `qo` of `cur`**: the pinned
operations above over the `Opt` closes (`WriterClosesQ`, `WriterBatchCloseQ`, `SrvLinkCloseQ`). -/
theorem writerEntryOpsBootOpt (γil : GName) (qo : Option Qp) (W : WriterPr GF := .ordinary) :
    EntryLinkOps (GF := GF) (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo where
  move γ γr _ lw := lkMoveK_writer γ γr.raft.raft lw γr γr.raft.raft.boot.length γil
  advance γ γr _ lw := lkStep_writer_advance γ γr lw γr.raft.raft.boot.length γil
  skip γ s i γr γw E k0 A m hp hi hlt hlen hid cm ht hd hc hc0 := by
    iintro #Hinv #Hp #Hlog #Hlb Hst
    ihave #HlbA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append A [m]) $$ Hlb
    ihave %hbk1 := restModelAt_bk_inv γr k0 A hc0 $$ [$Hlog $HlbA]
    have hbk : (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ A)).bk := by
      rw [hbk1, restModelAt_full _ _ _ _ (Nat.le_refl _)]
    rw [hbk] at hc
    iapply skip_done_writerOpt qo γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid (batchMeta_nonNormal γr.kv A m ht)
      (ilModel_rejected γr γr.raft.raft.boot.length A m cm ht hd hc) $$ Hinv Hp Hlb Hst
  close γ TM γr γw E k0 secured A m st ci b rt hlen hpre hid cm ht hd s γa hm d hb f bk bk' hbk hbk' hc0 _ := by
    iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩
    ihave #HlbA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append A [m]) $$ Hlb
    ihave %hbk1 := restModelAt_bk_inv γr k0 A hc0 $$ [$Hlog $HlbA]
    ihave %hbk2 := restModelAt_bk_inv γr k0 (A ++ [m]) hc0 $$ [$Hlog $Hlb]
    have hA : (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ A)).bk := by
      rw [hbk1, restModelAt_full _ _ _ _ (Nat.le_refl _)]
    have hAm : (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).bk =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ (A ++ [m]))).bk := by
      rw [hbk2, restModelAt_full _ _ _ _ (Nat.le_refl _)]
    have hbkB : bk = (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ A))).bk :=
      hbk.trans (restLeasesWith_bk_congrIL f _ _ _ hA)
    have hbk'B : ∀ n, membership.clusterBkts n → bk'.lookup n =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ (A ++ [m]))).bk.lookup n :=
      fun n hn => (hbk' n hn).trans (by rw [hAm])
    iapply writerEntry_closeOpt secured qo γ TM γr γw E γr.raft.raft.boot.length γil A m st ci b rt hlen hpre hid cm ht hd
      s γa hm d hb f bk bk' hbkB hbk'B W $$ [$Hinv $Hp $Hlog $Hlb]

theorem writerNormalOpsBootOpt (γil : GName) (qo : Option Qp) :
    NormalLinkOps (GF := GF) (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil) qo where
  move γ γr _ lw := lkMoveK_writer γ γr.raft.raft lw γr γr.raft.raft.boot.length γil
  nxT γ st γr γw E _ A m hlen hi hlt :=
    srvNxT_entry_atOpt qo γ st γr γw E A m hlen hi hlt _ (writerLink_lbRead γil γ γr γw γr.raft.raft.boot.length st)
  skip γ s i γr γw E _ A m hp hi hlt hlen hk hid hmeta :=
    skip_done_writerOpt qo γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid hmeta
      (ilModel_keepsRestE γr γr.raft.raft.boot.length A m hk)
  close := fun γ TM γr γw E _ A m st ci b rt hlen hpre {_ _ _ _ _ _} hk hid hcl _ _ =>
    hookClose_writer_unchangedOpt γr.raft.raft.boot.length γil qo γ TM γr γw E A m st ci b rt hlen hpre
      (ilModel_keepsRestE γr γr.raft.raft.boot.length A m hk) hid hcl
  lpPut γ γr γw E _ A m st c hpA hcS hnw := lpPut_writerOpt _ γ γr γw E γr.raft.raft.boot.length γil A m st c hpA hcS hnw
  lpClose γ γr γw E _ A m st c hlen hpre hk hid hcS _ _ _ :=
    lpClose_frameRow (lpClose_writerOpt _ γ γr γw E γr.raft.raft.boot.length γil A m st c hlen hpre hk hid hcS)

theorem writerClusterOpsBootOpt (γil : GName) (qo : Option Qp) (W : WriterPr GF := .ordinary) :
    NormalClusterOps (GF := GF) (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo where
  close γ TM γr γw E k0 A m st ci b rt hlen hpre rq ht hd hdec hk hv d f ids hc0 _ := by
    iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩
    ihave %hrest := restModelAt_eq_boot_of_normal γr k0 A m ht hc0 $$ [$Hlog $Hlb]
    rw [hrest]
    iapply writerCluster_closeOpt qo γ TM γr γw E γr.raft.raft.boot.length γil A m st ci b rt hlen hpre rq ht hd hdec hk hv
      d f ids W $$ [$Hinv $Hp $Hlog $Hlb]
  skip γ s i γr γw E k0 A m rq hp hi hlt hlen ht hd hdec hk hv hbk hid hc0 := by
    iintro #Hinv #Hp #Hlog #Hlb Hst
    ihave %hrest := restModelAt_eq_boot_of_normal γr k0 A m ht hc0 $$ [$Hlog $Hlb]
    rw [hrest] at hbk
    iapply skip_done_writerOpt qo γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid (batchMeta_cluster γr.kv A m rq ht hd hdec hk)
      (ilModel_cluster_noEff γr γr.raft.raft.boot.length A m rq ht hd hdec hk hv hbk) $$ Hinv Hp Hlb Hst

/-- Normal entries at the combined writer link, with the batch row available at close. -/
theorem writerNormalOpsCrBootOpt (γil : GName) (qo : Option Qp) :
    NormalLinkOps (GF := GF) (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil) qo true where
  move γ γr _ lw := crMoveK γ lw γr γr.raft.raft.boot.length γil
  nxT γ st γr γw E _ A m hlen hi hlt :=
    nxT_crOpt γil qo γ st γr γw E γr.raft.raft.boot.length A m hlen hi hlt
  skip γ s i γr γw E _ A m hp hi hlt hlen hk hid hmeta :=
    skip_crOpt γil qo γ s i γr γw E γr.raft.raft.boot.length A m hp hi hlt hlen hk hid hmeta
  close := fun γ TM γr γw E _ A m st ci b rt hlen hpre {_ _ _ _ _ _} hk hid hcl hrev hTM =>
    hookClose_cr_unchangedOpt γr.raft.raft.boot.length γil qo γ TM γr γw E A m st ci b rt hlen hpre
      (ilModel_keepsRestE γr γr.raft.raft.boot.length A m hk) hid hcl (hrev rfl) (hTM rfl)
  lpPut γ γr γw E _ A m st c hpA hcS hnw :=
    lpPut_crOpt qo γ γr γw E γr.raft.raft.boot.length γil A m st c hpA hcS hnw
  lpClose γ γr γw E _ A m st c hlen hpre hk hid hcS row hrev hTM :=
    lpClose_crAcc qo γ γr γw E γr.raft.raft.boot.length γil row (hTM rfl) A m st c hlen hpre hk hid hcS (hrev rfl)

/-- Cluster saves at the same combined link, transporting the boot prefix as in `writerClusterOpsBootOpt`. -/
theorem writerClusterOpsCrBootOpt (γil : GName) (qo : Option Qp) (W : WriterPr GF := .ordinary) :
    NormalClusterOps (GF := GF) (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo true where
  close γ TM γr γw E k0 A m st ci b rt hlen hpre rq ht hd hdec hk hv d f ids hc0 hTM := by
    iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩
    ihave %hrest := restModelAt_eq_boot_of_normal γr k0 A m ht hc0 $$ [$Hlog $Hlb]
    rw [hrest]
    iapply writerClusterCr_closeOpt qo γ TM γr γw E γr.raft.raft.boot.length γil A m st ci b rt hlen hpre rq ht hd hdec hk hv
      d f ids (hTM rfl) W $$ [$Hinv $Hp $Hlog $Hlb]
  skip γ s i γr γw E k0 A m rq hp hi hlt hlen ht hd hdec hk hv hbk hid hc0 := by
    iintro #Hinv #Hp #Hlog #Hlb Hst
    ihave %hrest := restModelAt_eq_boot_of_normal γr k0 A m ht hc0 $$ [$Hlog $Hlb]
    rw [hrest] at hbk
    iapply skip_done_crOpt qo γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid (batchMeta_cluster γr.kv A m rq ht hd hdec hk)
      (ilModel_cluster_noEff γr γr.raft.raft.boot.length A m rq ht hd hdec hk hv hbk) $$ Hinv Hp Hlb Hst

theorem skip_nodata_writerOpt (γil : GName) (qo : Option Qp) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName)
    (E : apply.AEnv GF) (k0 : Nat) (A : List EntryModel) (m : EntryModel) (hp : s.pending = false)
    (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i) (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (ht : m.typ = W32 0) (hd : m.data = []) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢
      srvLatePub γw γr E -∗ srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i } :=
  skip_done_writerOpt qo γ s i γr γw E k0 γil A m hp hi hlt hlen (kvModel_snoc_nonwrite γr.kv A m (Or.inl hd)) (batchMeta_nodata γr.kv A m ht hd)
    (ilModel_nodata γr k0 A m ht hd)

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- I-L. **`applyEntryNormal.specOnStage` at the installed writer and `srvPr`** (`specOn` at the Stage 1 names:
`wp_proofOnG` at `writerNormalOps`, `writerClusterOps` and `skip_nodata_writer`). -/
theorem EtcdServer.wp_applyEntryNormalWriterPart (γil : GName) :
    EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) (fun γr k0 ls => srvPr γr k0 ls) :=
  EtcdServer.applyEntryNormal.wp_proofOnG raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm
    consistentIndex.wp_ConsistentIndex consistentIndex.wp_SetConsistentIndex notify.Notifier.wp_Notify
    EtcdServer.wp_isLeader config.ServerConfig.wp_ElectionTimeout apply.wp_Apply apply.uberApplier.wp_Apply errors.wp_Is
    v3alarm.AlarmStore.wp_Get EtcdServer.wp_Logger zap.wp_String zap.wp_Int64 zap.wp_Error go_humanize.wp_Bytes
    zap.Logger.wp_Warn EtcdServer.wp_GoAttach EtcdServer.wp_MemberID mvcc.api.mvccApi_persistent_law_holds
    mvcc.api.mvccApi_mvccState_reachable_law_holds server_query_entry_on apply_auth_query_laws _ _
    (writerNormalOps γil) (writerClusterOps γil)
    (fun γ s i γr γw E k0 A m hp hi hlt hlen ht hd => skip_nodata_writer γil γ s i γr γw E k0 A m hp hi hlt hlen ht hd)
    (hcmp := normalCmpOps_plain (writerNormalOps γil) (ciKitOk_default _))

/-- I-L. **`applyEntryNormal.specOnStage` at the installed writer and `srvPr` pinned at `γr.raft.raft.boot.length`**
(matches `stageLink γil` and `stagePr` on `stageNames γr`, transporting arbitrary `k0`). -/
theorem EtcdServer.wp_applyEntryNormalWriterBoot (γil : GName) :
    EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => srvPr γr γr.raft.raft.boot.length ls) :=
  EtcdServer.applyEntryNormal.wp_proofOnG raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm
    consistentIndex.wp_ConsistentIndex consistentIndex.wp_SetConsistentIndex notify.Notifier.wp_Notify
    EtcdServer.wp_isLeader config.ServerConfig.wp_ElectionTimeout apply.wp_Apply apply.uberApplier.wp_Apply errors.wp_Is
    v3alarm.AlarmStore.wp_Get EtcdServer.wp_Logger zap.wp_String zap.wp_Int64 zap.wp_Error go_humanize.wp_Bytes
    zap.Logger.wp_Warn EtcdServer.wp_GoAttach EtcdServer.wp_MemberID mvcc.api.mvccApi_persistent_law_holds
    mvcc.api.mvccApi_mvccState_reachable_law_holds server_query_entry_on apply_auth_query_laws _ _
    (writerNormalOpsBoot γil) (writerClusterOpsBoot γil)
    (fun γ s i γr γw E _ A m hp hi hlt hlen ht hd =>
      skip_nodata_writer γil γ s i γr γw E γr.raft.raft.boot.length A m hp hi hlt hlen ht hd)
    (hcmp := normalCmpOps_plain (writerNormalOpsBoot γil) (ciKitOk_default _))


/-- I-L (zeldovich-4, the qo port). **`wp_applyEntryNormalWriterBoot` at any share `qo` of `cur`**: `wp_proofOnG` at the
pinned writer operations over the `Opt` closes. -/
theorem EtcdServer.wp_applyEntryNormalWriterBootOpt (γil : GName) (qo : Option Qp) (W : WriterPr GF := .ordinary) :
    EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo :=
  EtcdServer.applyEntryNormal.wp_proofOnG raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm
    consistentIndex.wp_ConsistentIndex consistentIndex.wp_SetConsistentIndex notify.Notifier.wp_Notify
    EtcdServer.wp_isLeader config.ServerConfig.wp_ElectionTimeout apply.wp_Apply apply.uberApplier.wp_Apply errors.wp_Is
    v3alarm.AlarmStore.wp_Get EtcdServer.wp_Logger zap.wp_String zap.wp_Int64 zap.wp_Error go_humanize.wp_Bytes
    zap.Logger.wp_Warn EtcdServer.wp_GoAttach EtcdServer.wp_MemberID mvcc.api.mvccApi_persistent_law_holds
    mvcc.api.mvccApi_mvccState_reachable_law_holds server_query_entry_on apply_auth_query_laws _ _
    (writerNormalOpsBootOpt γil qo) (writerClusterOpsBootOpt γil qo W)
    (fun γ s i γr γw E _ A m hp hi hlt hlen ht hd =>
      skip_nodata_writerOpt γil qo γ s i γr γw E γr.raft.raft.boot.length A m hp hi hlt hlen ht hd)
    (hcmp := normalCmpOps_plain (writerNormalOpsBootOpt γil qo) (ciKitOk_default _))

/-- All normal entries at the combined link. The same installed hook supplies the metadata
accessor to the KV, grant, revocation, lease-primary, cluster and compaction writers. -/
theorem EtcdServer.wp_applyEntryNormalCrBootOpt [HasExt reflectExt] (γil : GName) (qo : Option Qp) (W : WriterPr GF)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (TMsc : Cluster → TMFam GF)
    -- (ledger "Amendment D1 held family, layer 2") the server view's held family, carried
    {TMsch : Cluster → ApplyNames → TMFam GF}
    (hci : ∀ cl greg gdn i t rt, Tripc cl i t rt ⊢ CIPc cl greg gdn i t rt)
    (claimGuard : IProp GF)
    (hguard : ∀ cl i t rt, iprop(□ Tripc cl i t rt) ⊢ □ claimGuard)
    (hTMc : ∀ cl, tmClaimLaw (GF := GF) (TMsc cl) claimGuard)
    (tk : Option (ApplyLeaseTicket GF))
    (hpri : NormalPrimaryOps tk (fun γr _ w => crLink γr w γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo CIPc
      (crHookAt Tripc (qo.getD (1 : Qp).half)) TMsc TMsch) :
    EtcdServer.applyEntryNormal.specOnCr (tk := tk) (GF := GF) (hG := hG)
      (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo CIPc Tripc
      (crHookAt Tripc (qo.getD (1 : Qp).half)) (TMsc := TMsc) (TMsch := TMsch)
      (Chan := fun γ lw => { srvApi.srvChan γ lw with loan := true }) :=
  EtcdServer.applyEntryNormal.wp_proofOnG raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm
    consistentIndex.wp_ConsistentIndex consistentIndex.wp_SetConsistentIndex notify.Notifier.wp_Notify
    EtcdServer.wp_isLeader config.ServerConfig.wp_ElectionTimeout apply.wp_Apply apply.uberApplier.wp_Apply errors.wp_Is
    v3alarm.AlarmStore.wp_Get EtcdServer.wp_Logger zap.wp_String zap.wp_Int64 zap.wp_Error go_humanize.wp_Bytes
    zap.Logger.wp_Warn EtcdServer.wp_GoAttach EtcdServer.wp_MemberID mvcc.api.mvccApi_persistent_law_holds
    mvcc.api.mvccApi_mvccState_reachable_law_holds server_query_entry_on apply_auth_query_laws _ _
    (writerNormalOpsCrBootOpt γil qo) (writerClusterOpsCrBootOpt γil qo W)
    (fun γ s i γr γw E _ A m hp hi hlt hlen ht hd =>
      skip_nodata_crOpt γil qo γ s i γr γw E γr.raft.raft.boot.length A m hp hi hlt hlen ht hd)
    CIPc Tripc (crHookAt Tripc (qo.getD (1 : Qp).half)) TMsc (crHookAt_kit _ CIPc Tripc hci) claimGuard hguard hTMc
    (by
      intro γ ci cl TM lw f
      unfold crHookAt
      iintro ⟨-, %h⟩
      ipureintro; exact fun _ => h)
    (normalCmpOps_cr γil qo Tripc (fun γr _ => γr.raft.raft.boot.length)) (fun _ => srv_uber_kit_on)
    true (fun _ => writerAdminOpsCrBootOpt γil qo W Tripc)
    true (fun _ => EtcdServer.wp_applyEntryGrantCrBootOpt γil qo W CIPc Tripc TMsc
      (TMsch := TMsch) (writerNormalOpsCrBootOpt γil qo) hci)
    true (fun _ => EtcdServer.applyEntryNormal.wp_proofApplyEntryRevokeCrBootOpt γil qo W CIPc Tripc TMsc
      (TMsch := TMsch) (writerNormalOpsCrBootOpt γil qo) hci)
    (fun _ => writerMaskedOpsCrBootOpt γil qo) tk (fun _ => hpri)

/-- Restart uses the saved index and the claim row held by the pre-save lock. -/
theorem EtcdServer.wp_applyEntryNormalCrRestart [HasExt reflectExt] (γil g lw : GName) (qo : Option Qp) (W : WriterPr GF)
    (r : Option Nat) (IrB : backend.BNames → IProp GF) (QB : backend.BNames → w64 → IProp GF)
    -- (ledger "Amendment D1 held family, layer 2") the server view's held family, carried
    {TMsch : Cluster → ApplyNames → TMFam GF}
    (tk : Option (ApplyLeaseTicket GF))
    (hpri : NormalPrimaryOps tk (fun γr _ w => crLink γr w γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g)
      (crHookAt srvCITriple (qo.getD (1 : Qp).half)) (fun cl => rtClaimRow cl r lw IrB QB) TMsch) :
    EtcdServer.applyEntryNormal.specOnCr (tk := tk) (GF := GF) (hG := hG)
      (fun γr _ w => crLink γr w γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g) srvCITriple
      (crHookAt srvCITriple (qo.getD (1 : Qp).half)) (TMsc := fun cl => rtClaimRow cl r lw IrB QB) (TMsch := TMsch)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) := by
  refine EtcdServer.wp_applyEntryNormalCrBootOpt γil qo W (ciSavedAt g) srvCITriple
    (fun cl => rtClaimRow cl r lw IrB QB) (TMsch := TMsch) ?_ iprop(True) ?_ (fun cl => rtClaimRow_claimLaw cl r lw IrB QB) tk hpri
  · intro cl greg gdn i t rt
    unfold srvCITriple ciSavedAt srvCIP
    iintro ⟨Hp, %hn, Hr⟩
    isplitl [Hp]
    · iframe Hp; ileft; ipureintro; exact hn
    iright; iexact Hr
  · intros; iintro -; imodintro; itrivial

/-- On fresh boot the incoming entry already carries the publication guard
needed to change the lease-primary claim. -/
theorem EtcdServer.wp_applyEntryNormalCrFresh [HasExt reflectExt] (γil g lw : GName) (qo : Option Qp) (W : WriterPr GF)
    (r : Option Nat) (IrB : backend.BNames → IProp GF) (QB : backend.BNames → w64 → IProp GF)
    (tk : Option (ApplyLeaseTicket GF))
    (hpri : NormalPrimaryOps tk (fun γr _ w => crLink γr w γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw)
      (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half)) (fun cl => freshClaimRow cl r lw IrB QB) (fun cl _ => freshClaimRow cl r lw IrB QB)) :
    EtcdServer.applyEntryNormal.specOnCr (tk := tk) (GF := GF) (hG := hG)
      (fun γr _ w => crLink γr w γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw) (freshCITriple lw)
      (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half)) (TMsc := fun cl => freshClaimRow cl r lw IrB QB)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) := by
  refine EtcdServer.wp_applyEntryNormalCrBootOpt γil qo W (ciSavedFreshAt g lw) (freshCITriple lw)
    (fun cl => freshClaimRow cl r lw IrB QB) (ciKitOk_savedFresh g lw (qo.getD (1 : Qp).half)).2
    (latePublished lw) ?_ (fun cl => freshClaimRow_claimLaw cl r lw IrB QB) tk hpri
  intro cl i t rt
  iintro #Ht
  iunfold freshCITriple at Ht
  icases Ht with ⟨-, #Hp⟩
  imodintro; iexact Hp

/-- The fresh startup hook supplies the lock accessor before publication. -/
theorem EtcdServer.wp_compactionPostLockFresh (g : GName) (q : Qp)
    (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
    (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (hTM : ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerCI s γ ci cl TRow.triv (crLink γr lw k0 γil) (fun _ _ => ciSavedFresh g lw cl γ) }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook"))
        (Val #()))
    {{ (fn : GoFunc), RET #fn; ⌜fn ≠ func.nil⌝ ∗ crHookAt (freshCITriple lw) q γ ci cl TM lw #fn }} := by
  iintro %Φ ⟨#Hpkg,#Hci⟩ HΦ
  iapply (etcdserver.EtcdServer.getTxPostLockInsideApplyHook.wp_proofPostlockSavedQFresh g lw q consistentIndex.wp_ConsistentApplyingIndex
    consistentIndex.wp_UnsafeConsistentIndex consistentIndex.wp_SetConsistentIndex
    s γ ci cl TM (crLink γr lw k0 γil)
    (crMoveK γ lw γr k0 γil) (crStepHook γ γr lw k0 γil)) $$ [$Hpkg $Hci]
  iintro !> %fn ⟨%hne,#Hhook⟩
  iapply HΦ
  isplitr; · ipureintro; exact hne
  iunfold crHookAt
  isplitr
  · iapply ((ciKitOk_savedFresh g lw q).1 γ ci cl TM lw #fn)
    iexact Hhook
  ipureintro; exact hTM

end linked
end EtcdGrove
end Perennial
