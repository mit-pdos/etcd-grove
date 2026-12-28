/- I-L. Entry close steps at the installed writer link. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeasesOn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSnapshot

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. An empty normal entry leaves the image unchanged. -/
theorem ilModel_nodata (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (ht : m.typ = W32 0) (hd : m.data = []) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  simp only [ilModel, srvImgModelOn, ← List.append_assoc, kvLeases_snoc_nonwrite _ _ m (Or.inl hd),
    restModelAt_append, restEntry_nodata _ m _ ht hd, kvRaftOfOn_snoc]
  rw [kvEntryOn, ite_eq_right (fun h => h.2 hd)]

/-- I-L. An invalid membership change leaves even the membership buckets unchanged. -/
theorem ilModel_rejected (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (cm : ConfChangeM) (ht : m.typ ≠ W32 0) (hd : ccDecodeV1 m.data = some cm)
    (hc : membership.ccValidOn
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk cm = false) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  simp only [ilModel, srvImgModelOn, ← List.append_assoc, kvLeases_snoc_nonwrite _ _ m (Or.inr (Or.inl ht)),
    restModelAt_append, restEntry_cc _ m cm _ ht hd, kvRaftOfOn_snoc]
  rw [kvEntryOn, ite_eq_right (fun h => ht h.1), ccRest, ite_eq_right (fun h => absurd h.2 (by rw [hc]; decide))]

/-- I-L. The final index store moves only the cached index. -/
theorem lkStep_writer_advance (γ : ApplyNames) (γr : ReadNames) (γw : GName) (k0 : Nat) (γil : GName)
    (s : ApplyState) (i : w64) :
    lkStep γ (writerLink (srvLink (GF := GF) γr.raft.raft γw) γr k0 γil) iprop(True) s { s with k := i } := by
  unfold lkStep
  iintro H
  icases lkMoveK_writer γ γr.raft.raft γw γr k0 γil s i $$ H with ⟨-, HL⟩
  imodintro; iexact HL

theorem batchMeta_nonNormal (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (ht : m.typ ≠ W32 0) :
    crevOf γk (A ++ [m]) = crevOf γk A ∧ kvClaim γk (A ++ [m]) = kvClaim γk A := by
  simp only [crevOf_snoc, kvCrevEntry, kvClaim_snoc, claimStep, ht, false_and, ite_false, and_self]

/-- I-L. Close a skipped entry. Both models are unchanged and the committed prefix reaches its new index. -/
theorem skip_done_writer (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hmeta : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThread γ s ={⊤}=∗ applyThread γ { s with p := i } := by
  have hi' : uint.Z i = uint.Z s.p + 1 := by subst hi; word
  have hstep : lkStep γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil)
      iprop(srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m])) s { s with p := i } := by
    iintro ⟨⟨#HP, #HB⟩, HL⟩
    ihave #Hp := HP
    iunfold srvLatePub at Hp
    icases Hp with ⟨%nm, #Hp, -⟩
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hp $HL] with ⟨HL, Hil⟩
    have hS := lkStep_srvLink_skipId γ γr.raft.raft γw
      iprop(srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m])) s i hp hi'
      (fun nm => idRow_of_pub γw γr E A m i hlen hid nm)
      (by
        iintro ⟨⟨Hp, -⟩, HB⟩
        iunfold srvLatePub at Hp
        icases Hp with ⟨%nm, Hp, -⟩
        iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB])
      (lpAdv_id γw γ.ph γr E A m (uint.Z i) hlen.symm hmeta.2)
    unfold lkStep at hS
    imod hS $$ [HL] with HL
    · iframe HP HB HL
    ihave #Hid : ilIdRow γr k0 (uint.Z i) $$ []
    · iunfold ilIdRow
      iintro !> %A' #HA %ha
      have hl : A'.length = (A ++ [m]).length := by simp; omega
      ihave %he := srvRLogLb_eq_of_len γr A' (A ++ [m]) hl $$ [$HA $HB]
      ipureintro; rw [he, List.dropLast_concat]; exact hiI
    ihave #Hreach : ilReach γr (uint.Z i) $$ []
    · iunfold ilReach
      iexists (A ++ [m])
      iframe HB
      ipureintro; simp; omega
    iunfold restLinkAt at Hil
    icases Hil with ⟨%e, %he, #Hmeta, Hil⟩
    ihave #Hnext := batchMetaRows_skip γr s.eff s.p i A m hi' hlen hmeta $$ [$Hmeta $HB]
    imod il_skip γr k0 γ.ph.ls {s with eff := e} {s with eff := e, p := i} i hp hi' rfl rfl hp
      $$ [$Hid $Hreach $Hil] with Hil
    ihave Hil : restLinkAt γr k0 γ.ph.ls {s with p := i} $$ [Hil]
    · iunfold restLinkAt
      iexists e
      iframe Hil Hnext
      ipureintro; exact he
    imodintro
    iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hp $HL $Hil]
  iintro #Hinv #Hp #Hlb Hst
  ihave Hw : iprop(□ (True : IProp GF) -∗ □ (True : IProp GF)) $$ []
  · iintro #H; iexact H
  iapply (skip_doneR (Rw := TRow.triv) γ s i hp hi hlt _ _ hstep) $$ Hinv Hw [Hp Hlb] Hst
  iframe Hp Hlb

/-- I-L. Close an entry with an unchanged KV log after a physical write.
The lower bound comes from the image update under the batch lock. -/
theorem closeId_writer (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ monoNatLbOwn γ.ph.ls (A ++ [m]).length -∗ unbumpWit γw -∗ applyThread γ s ={⊤}=∗
      applyThread γ { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw := by
  have hstep : (iprop(unbumpWit γw ∗ srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗ monoNatLbOwn γ.ph.ls (A ++ [m]).length)) ∗
      consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) s ⊢ |==> (unbumpWit γw ∗
        consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) ⟨s.k,s.k,s.k,false⟩) := by
    iintro ⟨⟨Hu, #HP, #HB, #Hlb⟩, HL⟩
    ihave #Hp := HP
    iunfold srvLatePub at Hp
    icases Hp with ⟨%nm, #Hp, -⟩
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hp $HL] with ⟨HL, Hil⟩
    imod lkStep_srvLink_closeId γ γr.raft.raft γw _ s hk
      (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm)
      (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm hcl) $$ [Hu HL] with ⟨Hu, HL⟩
    · iframe Hu HP HB HL
    have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z s.k := by simp; omega
    ihave #Hreach : ilReach γr (uint.Z s.k) $$ []
    · iunfold ilReach
      iexists (A ++ [m])
      iframe HB
      ipureintro; exact hc.symm
    imod restLink_done γr k0 γ.ph.ls s _ hk hc $$ [$Hlb $Hreach $Hil] with Hil
    imodintro
    iframe Hu
    iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hp $HL $Hil]
  iintro #Hinv #Hp #Hlb #Hn Hu Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (writes_doneR (Rw := TRow.triv) γ s hp _ _ _ hstep) $$ Hinv Ht [Hu] Hst
  iframe Hu Hp Hlb Hn

/-- I-L. Dispatch leaves the membership buckets, lease table and auth state alone. -/
def keepsRest (k : apply.ReqKind) : Prop :=
  k ≠ .clusterVersionSet ∧ k ≠ .clusterMemberAttrSet ∧ k ≠ .leaseGrant ∧
  k ≠ .leaseRevoke ∧ k ≠ .alarm ∧ adminDispatchKind k ≠ true

theorem kv_keeps (k : apply.ReqKind) (h : apply.isKVKind k = true) : keepsRest k := by
  cases k <;> simp [apply.isKVKind, keepsRest, adminDispatchKind] at *

/-- I-L. Only dispatch matters, including for a request with multiple fields.
A KV write can change the log while preserving every component of ilModel. -/
theorem noRestChangeE (γr : ReadNames) (k0 : Nat) (A : List EntryModel)
    (m : EntryModel) (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq ≠ .clusterVersionSet ∧ apply.dispatchKind rq ≠ .clusterMemberAttrSet ∧
      apply.dispatchKind rq ≠ .leaseGrant ∧ apply.dispatchKind rq ≠ .leaseRevoke ∧ apply.dispatchKind rq ≠ .alarm ∧
      (adminDispatchKind (apply.dispatchKind rq) ≠ true ∨ apply.authQueryOk rq)) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  obtain ⟨hv, ha, hg, hr, hal, had⟩ := hk
  have h1 : rq.clusterVersionSet = none := by
    cases h : rq.clusterVersionSet with
    | none => rfl
    | some _ => simp [apply.dispatchKind, h] at hv
  have h2 : rq.clusterMemberAttrSet = none := by
    cases h : rq.clusterMemberAttrSet with
    | none => rfl
    | some _ => simp [apply.dispatchKind, h1, h] at ha
  have htab (lt : LeaseTable) (ch : apply.Chain) : chainTable ch rq lt = lt := by
    induction ch with
    | backend =>
      simp only [chainTable, backendTable] <;> split <;> first | contradiction | rfl
    | corrupt c ih => simp only [chainTable]; split <;> simp [ih]
    | capped c ih => simp only [chainTable]; split <;> simp [ih]
    | auth _ c ih => exact ih
    | quota c ih => exact ih
  have hlease (γk : KVNames) (L : List EntryModel) : kvLeases γk (L ++ [m]) = kvLeases γk L := by
    unfold kvLeases
    rcases kvFold_snoc_or γk L m (not_revokeSkipped_of_dec hdec hr) with h | h
    · rw [h]
    rw [h]
    rcases kvEntryOn_table_eq_or γk.c0 γk.ch0 (kvFold γk L) m with h | h
    · exact h
    rw [h]
    simp [kvTable, ht, hd, hdec, dispatchTable, htab]
  have hau (c : w64) (ch : apply.Chain) (s : OnState) : (kvEntryOn c ch s m).1 = s.1 := by
    rcases had with had | hqr
    rotate_left
    · -- (#102 item 5) an auth query keeps the whole state
      rw [kvEntryOn_query c ch s m rq hdec hqr]
    apply kvEntryOn_fst_of_not_adm
    rintro ⟨-, -, q, hq, -, h, -⟩
    have eq := Option.some.inj (hq.symm.trans hdec)
    subst q
    exact had h
  simp only [ilModel, srvImgModelOn, ← List.append_assoc, hlease,
    restModelAt_append, restEntry_normal _ m rq _ ht hd hdec,
    apply.restAfter_other rq _ _ h1 h2 hal, kvRaftOfOn_snoc, hau]

/-- `noRestChangeE` by the dispatch kind alone. -/
theorem noRestChange (γr : ReadNames) (k0 : Nat) (A : List EntryModel)
    (m : EntryModel) (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq)
    (hk : keepsRest (apply.dispatchKind rq)) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  obtain ⟨hv, ha, hg, hr, hal, had⟩ := hk
  exact noRestChangeE γr k0 A m rq ht hd hdec ⟨hv, ha, hg, hr, hal, Or.inl had⟩

/-- I-L. Advance the actual effect and processed indices. Keep the existing
rest counter and extend its identity interval. If a writer already raised
the counter to the entry, the interval can start there. -/
theorem restLink_kv (γr : ReadNames) (k0 : Nat) (ls : GName) (s : ApplyState)
    (hk : uint.Z s.k = uint.Z s.p + 1) :
    ilIdRow (GF := GF) γr k0 (uint.Z s.k) ∗ ilReach γr (uint.Z s.k) ∗ restLinkAt γr k0 ls s ⊢
      |==> restLinkAt γr k0 ls ⟨s.k,s.k,s.k,false⟩ := by
  unfold restLinkAt ilLk
  iintro ⟨#Hid, #Hrk, ⟨%e, %he, -, %n, Hn, %hok, #Hrows, #Hrp⟩⟩
  simp only [ilBound] at hok
  by_cases hep : uint.Z e ≤ uint.Z s.p
  rotate_left
  · have h1 : uint.Z γr.raft.ai0 + n = uint.Z s.k := by split at hok <;> omega
    imodintro
    iexists s.k
    isplitr
    · ipureintro; exact Int.le_refl _
    isplitr; · iapply batchMetaRows_at
    iexists n
    iframe Hn Hrk
    isplitr
    · ipureintro; simp only [ilBound, Bool.false_eq_true, ↓reduceIte]; omega
    iapply ilRows_at
  ihave #Hrows' := ilRows_snoc γr k0 (uint.Z e) (uint.Z s.p) (uint.Z s.k) (by omega) (by omega) hk $$ [$Hrows $Hid]
  imodintro
  iexists e
  isplitr
  · ipureintro; simp only; omega
  isplitr; · iapply batchMetaRows_at
  iexists n
  iframe Hn Hrows' Hrk
  ipureintro
  simp only [ilBound, Bool.false_eq_true, ↓reduceIte]
  split at hok <;> omega

/-- I-L. The KV mirror takes the actual channel outcome. Both outcomes
extend the same rest agreement, using the committed entry's identity. -/
theorem closeRestSame (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      ((unbumpWit γw ∗ ⌜kvModel γr.kv (A ++ [m]) = kvModel γr.kv A⌝) ∨ bumpWit γw) -∗
      applyThread γ s ={⊤}=∗
      applyThread γ { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw := by
  have hstep : (iprop(((unbumpWit γw ∗ ⌜kvModel γr.kv (A ++ [m]) = kvModel γr.kv A⌝) ∨ bumpWit γw) ∗
      srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))) ∗
      consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) s ⊢ |==> (unbumpWit γw ∗
        consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) ⟨s.k,s.k,s.k,false⟩) := by
    iintro ⟨⟨Hu, #HP, #HB⟩, HL⟩
    ihave #Hp := HP
    iunfold srvLatePub at Hp
    icases Hp with ⟨%nm, #Hp, -⟩
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hp $HL] with ⟨HL, Hil⟩
    ihave Hstep : iprop(|==> (unbumpWit γw ∗ consLk γ (srvLink γr.raft.raft γw) ⟨s.k,s.k,s.k,false⟩))
        $$ [Hu HL]
    · icases Hu with (⟨Hu, %hid⟩ | Hw)
      · iapply lkStep_srvLink_closeId γ γr.raft.raft γw _ s hk
          (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm)
          (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm hcl)
        iframe Hu HP HB HL
      imod (lkStep_srvLink_doneBumped γ γr.raft.raft γw s hk hp _
          (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm hcl)) $$ [Hw HL] with ⟨⟨Hu, -⟩, HL⟩
      · iframe Hw HP HB HL
      imodintro; iframe Hu HL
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
    imodintro
    iframe Hu
    iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hp $HL $Hil]
  iintro #Hinv #Hp #Hlb Hu Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (writes_doneR (Rw := TRow.triv) γ s hp _ _ _ hstep) $$ Hinv Ht [Hu] Hst
  iframe Hu Hp Hlb

open go_etcd_io.etcd.server.v3.etcdserver.cindex

/-- I-L. The unchanged-rest hook close at the installed writer. The input
and both outcomes are those of srvChan, including the closeOk evidence. -/
theorem hookClose_writer_unchanged (k0 : Nat) (γil : GName) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    {c : apply.Chain} {rq : apply.IRRModel} {log : mvcc.Log} {lg : Bool} {T : List w64} {X : apply.Outcome → Prop}
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A)
    (hid : apply.closeOk c rq log lg T X log → kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      (hookDone γ TM ∗ applyThread γ { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗
        unbumpWit γw) -∗
      ∃ x : (srvApi.srvChan γ γw).X, (srvApi.srvChan (GF := GF) γ γw).I x ∗
        ((((srvApi.srvChan γ γw).I x ∗ ⌜apply.closeOk c rq log lg T X log⌝) ∨ ∃ pend,
          (srvApi.srvChan γ γw).O pend x ∗ ⌜apply.closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗
        batchLockInv γ TM ∗ (applyThread γ ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗
          ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)) := by
  obtain ⟨-, hi, hlt, -, -⟩ := hpre
  have hk : uint.Z ({ st with k := m.index, pending := true } : ApplyState).k =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).p + 1 := by
    dsimp only; rw [hi] at hlt ⊢; word
  have hlen' : uint.Z γr.raft.ai0 + A.length + 1 =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).k := by dsimp only; omega
  iintro #Hinv #Hp #Hlb ⟨Hdone, Hst, Happ, Hrtm, Hbe, Hl, Hu⟩
  iunfold hookDone at Hdone
  icases Hdone with ⟨%mm, Hmt, HTM, #Hreg⟩
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  iexists ({ st with k := m.index, pending := true } : ApplyState)
  simp only [srvApi.srvChan]
  isplitl [Hst Hu]
  · iframe Hst Hu
  iintro Hc
  ihave Hfin : iprop(|={⊤}=> applyThread γ ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗ unbumpWit γw)
    $$ [Hc Hcu]
  · icases Hc with (⟨⟨Hst, -, Hu⟩, %Hok⟩ | ⟨%pend, ⟨Hst, Hw⟩, %Hok⟩)
    · iapply (closeRestSame γ _ γr γw E k0 γil A m rfl hk hlen' hiI hcl) $$ Hinv Hp Hlb [Hu] [Hst Hcu]
      ileft; iframe Hu; ipureintro; exact hid Hok
      iunfold applyThread; iframe Hst Hcu
    icases Hw with (⟨%hpd, Hu⟩ | Hw)
    · subst hpd
      have Hok' : apply.closeOk c rq log lg T X log := by
        simpa only [mvcc.commitLog, ↓reduceIte] using Hok
      iapply (closeRestSame γ _ γr γw E k0 γil A m rfl hk hlen' hiI hcl) $$ Hinv Hp Hlb [Hu] [Hst Hcu]
      ileft; iframe Hu; ipureintro; exact hid Hok'
      iunfold applyThread; iframe Hst Hcu
    iapply (closeRestSame γ _ γr γw E k0 γil A m rfl hk hlen' hiI hcl) $$ Hinv Hp Hlb [Hw] [Hst Hcu]
    iright; iexact Hw
    iunfold applyThread; iframe Hst Hcu
  imod Hfin with ⟨Hst, Htok, Hu⟩
  imodintro
  iframe Happ Hrtm Hbe Hl Hu Hst
  iunfold batchLockInv; iexists mm; iframe; iexact Hreg

end Perennial.EtcdGrove.etcd_dist.Skel
