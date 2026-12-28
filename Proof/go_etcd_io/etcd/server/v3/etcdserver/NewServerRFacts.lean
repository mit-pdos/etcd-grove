/-
**The restart construction's sub-facts** (restart S6 B2, 2026-11-14): the lemmas `NewServer.wp_proofR`
(`NewServerR.lean`) uses that no other proof provides yet, each stated here so that the main proof
stays a copy of `NewServer.wp_proofG`'s with the boot steps replaced. Lean-first.

STATUS: done (no `sorry`, 2026-11-14). The copy of `authStoreKit` that was here (`authStoreKitR`) went
with restart S5's leftovers: `authStoreKit` itself takes a restart's auth bucket.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestAlarm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuiltRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeases
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSrv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyKVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestPeers
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRecvOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestConf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeasesOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTimeGhost

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ## (m5a, h12) The mode-on model at a lease mode other than `revocable` attaches no key to a lease

`kvRaftOfOn_restorable`'s, at any `lm ≠ .revocable` (a grant writes nothing, a revocation cannot occur): the
restart's `LogNoLease` (the lessor restarts with no items) at the restart specs' premise `lm ≠ .revocable`. -/

/-- A mode-on plain entry's write is restorable (`kvEntry_growsOk`'s, an admin entry writing
nothing). -/
theorem kvEntry_growsOkOnNR [GooseExts] (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable)
    (log : mvcc.Log) (m : EntryModel) {lm : lease.Mode} (hlm : lm ≠ .revocable) (hm : plainEntryOn lm m) (hl : mvcc.LogNoLease log) :
    growsOk log (kvEntry c₀ ch lt log m) := by
  unfold kvEntry
  split
  · rename_i ht
    split
    · exact growsOk_refl _
    · rename_i hd
      split
      · rename_i rq hdec
        unfold dispatchLog
        split
        · exact growsOk_refl _
        · split
          · rcases hm ht hd rq hdec with h | hc
            · rcases h with ((hp | hg | hr | hpr | hag) | ⟨ha, -⟩)
              · rcases hp with hp | ⟨hr, -⟩
                · exact chainLog_growsOk rq lt log hp.1 hl ch
                · exact absurd hr hlm
              · exact chainLog_growsOk_lease rq lt log (Or.inl hg.2.1) ch
              · exact chainLog_growsOk_lease rq lt log (Or.inr hr.2.1) ch
              · rw [chainLog_nonwrite rq lt log (primaryPropOk_nonwrite rq hpr) ch]
                exact growsOk_refl _
              · rw [chainLog_nonwrite rq lt log (alarmPropOk_nonwrite rq hag) ch]
                exact growsOk_refl _
              · rw [chainLog_nonwrite rq lt log (adminKindOk_kind rq ha).1 ch]
                exact growsOk_refl _
            · rw [chainLog_nonwrite rq lt log (hc.elim (fun hc => by rw [hc.1.1]; simp [writeKind])
                (fun hq => (authQueryOk_other rq hq).1)) ch]
              exact growsOk_refl _
          · exact growsOk_refl _
      · exact growsOk_refl _
  · exact growsOk_refl _

/-- A mode-on plain entry's step of the mode-on model is restorable. -/
theorem kvEntryOn_growsOkNR [GooseExts] (c₀ : w64) (ch : apply.Chain)
    (s : OnState) (m : EntryModel) {lm : lease.Mode} (hlm : lm ≠ .revocable) (hm : plainEntryOn lm m)
    (hl : mvcc.LogNoLease s.2.1) : growsOk s.2.1 (kvEntryOn c₀ ch s m).2.1 := by
  unfold kvEntryOn
  split
  · split
    · split
      · exact growsOk_refl _
      · split
        · exact growsOk_refl _
        · split
          · exact growsOk_refl _
          · exact kvEntry_growsOkOnNR c₀ ch s.2.2 s.2.1 m hlm hm hl
    · exact growsOk_refl _
  · exact kvEntry_growsOkOnNR c₀ ch s.2.2 s.2.1 m hlm hm hl

/-- **The mode-on model of a mode-on log, from a lease-free start, is restorable**
(`kvRaftSt_restorable`'s). -/
theorem kvRaftOfOn_restorableNR [GooseExts] (c₀ : w64) (ch : apply.Chain) {lm : lease.Mode} (hlm : lm ≠ .revocable) :
    ∀ (s₀ : OnState) (A : List EntryModel), plainLogOn lm A →
      mvcc.LogNoLease s₀.2.1 →
      mvcc.LogNoLease (kvRaftOfOn c₀ ch s₀ A).2.1 ∧
        ∀ cs ∈ (kvRaftOfOn c₀ ch s₀ A).2.1.drop s₀.2.1.length, cs ≠ []
  | s₀, [], _, hl => ⟨hl, by simp [kvRaftOfOn_nil]⟩
  | s₀, m :: A, hA, hl => by
    have hm : plainEntryOn lm m := hA m (by simp)
    have hA' : plainLogOn lm A := fun m' h => hA m' (by simp [h])
    have hk : kvRaftOfOn c₀ ch s₀ (m :: A) = kvRaftOfOn c₀ ch (kvEntryOn c₀ ch s₀ m) A := rfl
    rw [hk]
    rcases kvEntryOn_growsOkNR c₀ ch s₀ m hlm hm hl with he | ⟨cs, ⟨hne, hcs⟩, he⟩
    · have h := kvRaftOfOn_restorableNR c₀ ch hlm (kvEntryOn c₀ ch s₀ m) A hA' (by rw [he]; exact hl)
      rw [he] at h; exact h
    · have hl' : mvcc.LogNoLease (s₀.2.1 ++ [cs]) := by
        intro cs' h
        rcases List.mem_append.1 h with h | h
        · exact hl cs' h
        · simp only [List.mem_singleton] at h; subst h; exact hcs
      obtain ⟨h1, h2⟩ := kvRaftOfOn_restorableNR c₀ ch hlm (kvEntryOn c₀ ch s₀ m) A hA'
        (by rw [he]; exact hl')
      rw [he] at h2
      refine ⟨h1, ?_⟩
      obtain ⟨T, hT⟩ := kvRaftOfOn_extends c₀ ch (kvEntryOn c₀ ch s₀ m) A
      rw [he] at hT
      rw [← hT] at h2 ⊢
      intro cs' h
      rw [List.drop_append_of_le_length (by simp)] at h
      rcases List.mem_append.1 h with h | h
      · rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length] at h
        simp only [List.nil_append, List.mem_singleton] at h
        subst h; exact hne
      · apply h2
        rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length]
        simpa using h


section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The restarted names' compaction revision of a log is the stopped one's. -/
theorem restartNames_crevOf {ρ ρ' : ReqNames} (h : restartNames ρ ρ') (A : List EntryModel) :
    crevOf ρ'.rd.kv A = crevOf ρ.rd.kv A := by
  obtain ⟨-, h2, h3, -⟩ := h.2.1
  unfold crevOf; rw [h2, h3]

/-- (claim tie step 4, A3) The restarted names' claim of a log is the stopped one's. -/
theorem restartNames_kvClaim {ρ ρ' : ReqNames} (h : restartNames ρ ρ') (A : List EntryModel) :
    kvClaim ρ'.rd.kv A = kvClaim ρ.rd.kv A := by
  unfold kvClaim; rw [h.2.1.2.1]

/-- The leased rest image reads only the KV names' start values (`c0`, `ch0`): the restarted names'
is the stopped one's. -/
theorem restartNames_bkRestAtL {ρ ρ' : ReqNames} (h : restartNames ρ ρ') (b : List EntryM)
    (L : List EntryModel) (D : backend.Data) :
    bkRestAtL ρ'.rd.kv b L D ↔ bkRestAtL ρ.rd.kv b L D := by
  obtain ⟨-, h2, h3, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := h.2.1
  unfold bkRestAtL; rw [h2, h3, ht]

/-- The restarted names' lease table and leased image but the auth buckets are the stopped one's (m5a:
`restartNames_bkRestAtL`'s, at the merged model's table). -/
theorem restartNames_bkRestAtNAL {ρ ρ' : ReqNames} (h : restartNames ρ ρ') (b : List EntryM)
    (L : List EntryModel) (D : backend.Data) :
    bkRestAtNAL ρ'.rd.kv.lt.mt (kvLeases ρ'.rd.kv L) ρ'.rd.kv.c0 b L D ↔
      bkRestAtNAL ρ.rd.kv.lt.mt (kvLeases ρ.rd.kv L) ρ.rd.kv.c0 b L D := by
  obtain ⟨-, h2, h3, h4, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := h.2.1
  unfold kvLeases kvFold; rw [h2, h3, h4, ht]

/-- (The restarted lessor's requested TTLs) **`tableReq` of a table is at most the records' TTLs**,
for records whose ids are the table's (`imageLeasesAt_recs`'s facts): `NewLessor.spec`'s premise at
`reqOf := tableReq T`. -/
theorem tableReq_le_recs (T : LeaseTable) (recs : List (w64 × w64 × w64)) (hn : T.ids.Nodup)
    (hperm : (recs.map (·.1)).Perm T.ids)
    (hge : ∀ x ∈ recs, ∀ p ∈ T, p.1 = x.1 → sint.Z p.2 ≤ sint.Z x.2.1) :
    ∀ x ∈ recs, sint.Z (tableReq T x.1) ≤ sint.Z x.2.1 := by
  intro x hx
  have hm : x.1 ∈ T.ids := hperm.subset (List.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
  rw [← hp1, tableReq_of_mem hn hp]
  exact hge x hx p hp hp1

/-- **The image's committed log passes `Recover`'s version check** (restart S6, CP2: the restart
contract's `clusterVerLogOk L` at the image's `L = pre ++ A`, from the stopped incarnation's KV
invariant, `kv_log_verOkOn` (no-mode N3 m5a: over the one `kvInv`; until then in `BuiltRestart`); see `bootstrapRestartContract`'s docstring, "The cluster version"). -/
theorem restart_clusterVerLogOk (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel)
    (hpre : γ.pre = []) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ A ={⊤}=∗
      ⌜clusterVerLogOk (γ.pre ++ A)⌝ := by
  iintro #HkI #HrI #HA
  rw [hpre, List.nil_append]
  iapply kv_log_verOkOn γ γk A $$ HkI HrI HA

/-- (no-mode N3 m5a: a copy of `StopShutdown`'s `stop_imageConf`, whose module is on hold with the stop's design;
at `imageRestAt`'s m5a body) **The stopped member's configuration point** (`srvDiskImage`'s): at the applied index `i` of
the server's log `A` (a first start: `pre = []`, `ai0 = 0`), past the bootstrap log, raft's
membership is the voters' simple one (`srv_confAt_simple`), and every conf state a restart can
build from the image's `members` bucket is it (`RestConf.restModel_confState`, its premises from
`srvRaftLogInv` and the committed log's conf changes, `srv_committed_ccBoot`), the
voters the bootstrap log's members, distinct (`srvRaftLogInv`'s; R2c-1, until then a premise). -/
theorem restart_imageConf (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel)
    (D : backend.Data) (i : w64) (hpre : γ.pre = []) (hi : uint.nat i = A.length)
    (hc0 : γk.c0 = W64 0)
    (hboot : γ.raft.boot.length ≤ A.length)
    (himg : imageRestAt γk γ.raft.boot i (γ.pre ++ A) D) :
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ A ⊢
      |={⊤}=> confAt γ.raft.cl (uint.nat i) (Membership.simple γ.raft.cfg) ∗
        ⌜∀ cs, v3ConfStateIs D cs → confStateIs cs (Membership.simple γ.raft.cfg)⌝ := by
  iintro ⟨#Hinv, #HA⟩
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -, -, -, #Hb, %Hvs0⟩
  have hvs : _ ∧ _ := ⟨Hvs0.2.1, Hvs0.2.2.1⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hpfx := srvRLogLb_prefix γ _ A $$ [Hb HA]
  · iframe Hb HA
  ihave #HA' := HA
  iunfold srvRLogLb at HA'
  icases HA' with ⟨#Hl, %Hidx⟩
  have hlen : uint.nat i ≤ (srvLE γ A).length := by simp [srvLE, hpre, hi]
  imod srv_confAt_simple γ (srvLE γ A) (uint.nat i) hlen ⊤ (fun _ _ => CoPset.mem_full)
    (fun _ _ => CoPset.mem_full) $$ [Hinv Hl] with #Hc
  · iframe Hinv Hl
  imod srv_committed_ccBoot γ (srvLE γ A) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hinv Hl] with %Hcc
  · iframe Hinv Hl
  imodintro
  iframe Hc
  ipureintro
  -- the log is the bootstrap log and the rest `R`
  obtain ⟨R, hR⟩ : (γ.raft.boot.map EntryModel.ofM) <+: A := by
    rcases Hpfx with h | h
    · exact h
    · have hl := h.length_le
      simp only [List.length_map] at hl
      have : A = γ.raft.boot.map EntryModel.ofM :=
        h.eq_of_length (by simp only [List.length_map]; omega)
      rw [this]; exact List.prefix_refl _
  -- a committed entry's conf change is `ccApplyOk`'s
  have hcfg : γ.raft.cfg = GMap.listToSet γ.raft.vs := rfl
  have hmem : ∀ m ∈ A, m.typ = W32 1 → ccWideOk γ.raft.cfg m.data := fun m hm ht =>
    Hcc m.toLE (by simp only [srvLE, hpre, List.nil_append]; exact List.mem_map_of_mem hm) ht
  have hbcc : ∀ e ∈ γ.raft.boot, ∀ cc, ccDecodeV1 e.Data' = some cc →
      ccAddOk (GMap.listToSet γ.raft.vs) cc :=
    -- (route B) the boot policy's, `srvClusterOk`'s boot fact
    fun e he cc hd => Hbcc0 e he cc hd
  have hcc : ∀ e ∈ R, e.typ ≠ W32 0 → ∀ cc, ccDecodeV1 e.data = some cc →
      ccApplyOk (GMap.listToSet γ.raft.vs) cc := by
    intro e he hne cc hd
    have hin : e ∈ A := by rw [← hR]; exact List.mem_append_right _ he
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hin
    obtain ⟨-, hty⟩ := Hidx k e (by rw [← hke]; exact List.getElem?_eq_getElem hk)
    rcases hty with h0 | ⟨h1, -⟩
    · exact absurd h0 hne
    · exact hmem e hin h1 cc hd
  -- the `members` bucket is the rest model's
  obtain ⟨-, -, ⟨f, -, hf⟩, -⟩ := himg
  have hD : D.lookup go!"members" =
      (restModel (W64 0) γ.raft.boot (γ.raft.boot.map EntryModel.ofM ++ R)).bk.lookup
        go!"members" := by
    rw [hf go!"members" (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide), restLeasesWith_lookup_other _ _ _ _
      (by decide), hpre, List.nil_append, hR, hc0]
  have h := restModel_confState γ.raft.vs γ.raft.boot R hvs.2 hvs.1 Hurl hbcc hcc D hD
  exact h

/-- (no-mode N3 m5a) `dbImage_kv_congr` for the one image certificate (`dbImageOn`): its KV names are read only
through `c0`, `ch0`, `log0`. -/
theorem dbImageOn_kv_congr {γ : ServerRaftNames} {γk γk' : KVNames} {i : w64} {D : backend.Data}
    (h0 : γk.c0 = γk'.c0) (h1 : γk.ch0 = γk'.ch0) (h2 : γk.log0 = γk'.log0)
    (h3 : γk.lt.mt = γk'.lt.mt) :
    dbImageOn (GF := GF) γ γk i D ⊢ dbImageOn γ γk' i D := by
  have hk : ∀ A, kvModel γk A = kvModel γk' A := by
    intro A; simp only [kvModel, kvFold, h0, h1, h2]
  have hc : ∀ A, crevOf γk A = crevOf γk' A := by
    intro A; simp only [crevOf, h0, h1]
  have ha : ∀ A, kvAuth γk A = kvAuth γk' A := by
    intro A; simp only [kvAuth, kvFold, h0, h1, h2]
  iintro H
  iunfold dbImageOn at H
  iunfold dbImageOn
  icases H with ⟨%A, %u, #Hlb, %h, #Hr⟩
  iexists A, u
  iframe Hlb
  rw [← hk, ← hc]
  iframe Hr
  ipureintro
  unfold imageRestAtOn at h ⊢
  obtain ⟨hi, ⟨hci, ht, hrest, hau⟩, hre⟩ := h
  have hl : kvLeases γk (γ.pre ++ A) = kvLeases γk' (γ.pre ++ A) := by
    simp only [kvLeases, kvFold, h0, h1, h2]
  exact ⟨hi, ⟨hci, ht, by rw [← hl, ← h0, ← h3]; exact hrest, by rw [← ha]; exact hau⟩,
    ⟨hre.1, by rw [hre.2.1]; simp only [kvClaim, h0], hre.2.2⟩⟩

/-- (no-mode N3 m5a) **An image at the start's auth state** (`imageRestAt`'s body) from the one image's
(`imageRestAtOn`), when the committed log's auth state is the start's (at `au = false`, `kvAuth_st0_of_lb`). -/
theorem imageRestAt_of_on {γk : KVNames} {bootLog : List EntryM} {i : w64} {L A : List EntryModel}
    {D : backend.Data} (h : imageRestAtOn γk bootLog i L A D) (hst : kvAuth γk A = srvAuthSt0) :
    imageRestAt γk bootLog i L D := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, hst ▸ h4⟩

/-- (no-mode N3 m5a) **The applied index's published auth state at a restart** (`appliedPubM` at the image's
index `i`, `uint.Z i = |A|`): the auth state the store published at its boot (`srvAuthSt0`, `authApplyResPre_publish`)
is the committed log's (`kvAuth γr.kv A = srvAuthSt0`, at `au = false`: `kvAuth_st0_of_lb`). -/
theorem appliedPubM_restart (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (i : w64)
    (hai : γr.raft.ai0 = W64 0) (hi : uint.Z i = A.length) (hst : kvAuth γr.kv A = srvAuthSt0) :
    srvRLogLb (GF := GF) γr.raft A ⊢ authPubAt E.authMode srvAuthSt0 -∗
      mvcc.api.compactFloor E.γ (crevOf γr.kv A) -∗ appliedPubM E γr i := by
  iintro #HL #Hp #Hfloor
  unfold appliedPubM
  iexists A
  iframe HL Hfloor
  isplitr
  · ipureintro; rw [hai, hi]; word
  unfold kvAuth kvFold at hst
  rw [← kvRaftOfOn_kvMask_fst _ _ A _ _ rfl, hst]; iexact Hp

/-- (no-mode N3 m5a) **The committed log's compaction revision is the cluster's permit**, over the one `kvInv`
(`crevOf_permit`'s proof, with `kv_entry_claim_on` and `kv_revLbZ_of_rlogLb_on`). -/
theorem crevOf_permitOn (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ A ={⊤}=∗
      (⌜crevOf γk A = -1⌝ ∨ kvCmpPermit γk (crevOf γk A)) := by
  suffices h : ∀ L : List EntryModel, ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗
      srvRLogLb γ L.reverse ={⊤}=∗ (⌜crevOf γk L.reverse = -1⌝ ∨ kvCmpPermit γk (crevOf γk L.reverse)) by
    have := h A.reverse; rw [List.reverse_reverse] at this; exact this
  intro L
  induction L with
  | nil =>
    iintro - - -
    imodintro; ileft; ipureintro; rfl
  | cons m L ih =>
    rw [List.reverse_cons]
    generalize L.reverse = B at ih ⊢
    iintro #Hinv #Hr #HA
    ihave #HB : srvRLogLb (GF := GF) γ B $$ []
    · iapply srvRLogLb_mono γ B (B ++ [m]) (List.prefix_append _ _) $$ HA
    imod ih $$ Hinv Hr HB with Hih
    imod kv_entry_claim_on γ γk B m $$ Hinv Hr HA with %Hcl
    rw [crevOf_snoc]
    rcases kvCrevEntry_cases γk.c0 γk.ch0 (crevOf γk B) m with heq | ⟨rq, r, ht, hd, hdec, hk, hrc, heq⟩
    · rw [heq]; imodintro; iexact Hih
    · obtain ⟨hc, hrl⟩ := Hcl ht hd rq hdec hk
      have h1 : 1 ≤ sint.Z r := by
        obtain ⟨⟨-, r', hr', h1⟩, -⟩ := hc
        rw [hrc] at hr'; cases hr'; exact h1
      have h2 := hrl r hrc
      rw [heq]
      imod kv_revLbZ_of_rlogLb_on γ γk B (sint.Z r + γk.cret) h2 $$ Hinv Hr HB with #Hlb
      imodintro
      iright
      iunfold kvCmpPermit
      isplitr
      · ipureintro; omega
      iexact Hlb

/-- (The restarted lessor's guard) **A cluster that grants no lease has an empty applied table**:
the image's lease bucket holds no record unless `lg`: with `lg = false` the committed log is plain in
the lease mode `none` (`kv_log_plain`), which leaves the table (`kvTableOf_plainM`). -/
theorem restart_noGrant (γr : ReadNames) (A : List EntryModel) (hpre : γr.raft.pre = []) :
    ⊢ kvInv (GF := GF) γr.raft γr.kv -∗ srvRaftLogInv γr.raft -∗ srvRLogLb γr.raft A ={⊤}=∗
      ⌜γr.kv.lg = false → (appliedTableM γr A).ids = []⌝ := by
  iintro #Hkv #Hr #HA
  imod kv_log_plainOn γr.raft γr.kv A $$ Hkv Hr HA with %Hpl
  imodintro
  ipureintro
  intro hlg
  have hlm : γr.kv.lm = .none := by
    rw [KVNames.lg_eq] at hlg; simpa using hlg
  have hp := Hpl
  rw [hlm] at hp
  rw [appliedTableM_true, hpre, List.nil_append, kvLeasesOn_none _ A hp]
  rfl

/-- (#90 pg65, S8c's (B) restart arms; ruling 2 of coordinator-E #84 7608895673) **The recovered records' TTLs are
the server's TTL pin's** (`srvWlt`): the backend-record wand of `lease.NewLessor.spec`/`Recover.spec` at the server's
pin, for records whose ids are the applied table's and whose TTLs are their requests' `grantTTL` at the member's
minimum (`imageLeasesAtT_recs`' last conjunct, `leaseTTLsMt`), from the committed `A`'s requested log (the KV
invariant's tie `γk.rlog = γ.raft.log`, `kvModel_eqv`) and `grantTTL_idem`. -/
theorem restart_ttlPin (γr : ReadNames) (A : List EntryModel) (hpre : γr.raft.pre = []) (mt : w64)
    (hmt : mt = γr.kv.lt.mt) (recs : List (w64 × w64 × w64))
    (hperm : (recs.map (·.1)).Perm (appliedTableM γr A).ids)
    (hT : ∀ x ∈ recs, ∀ p ∈ appliedTableM γr A, p.1 = x.1 → x.2.1 = lease.grantTTL γr.kv.lt.mt p.2) :
    ⊢ kvInv (GF := GF) γr.raft γr.kv -∗ srvRaftLogInv γr.raft -∗ srvRLogLb γr.raft A ={⊤}=∗
      □ (∀ (γl : GName) (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗
        srvWlt γr.kv γl id (sint.Z (lease.grantTTL mt tr))) := by
  iintro #Hkv #Hr #HA
  imod (srvReqLogLb_of_rlogLb γr.raft ⊤ (fun _ _ => CoPset.mem_full) A) $$ Hr HA with ⟨%L₀, #HL0, %Heqv⟩
  iunfold kvInv at Hkv
  icases Hkv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  have hc : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0 := Hok.2.2.2.1
  have hrl : γr.kv.rlog = γr.raft.raft.log := Hok.2.2.2.2.2.2.1
  have hlv : kvLeases γr.kv L₀ = appliedTableM γr A := by
    rw [appliedTableM_true, hpre, List.nil_append]
    exact (kvModel_eqv γr.raft γr.kv A L₀ Heqv hc).2.symm
  imodintro
  imodintro
  iintro %γl %id %tr %hmem
  unfold srvWlt
  split
  · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hmem
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨rfl, rfl⟩ := hxe
    have hid : x.1 ∈ (appliedTableM γr A).ids := hperm.subset (List.mem_map_of_mem hx)
    obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hid
    have hx2 := hT x hx p hp hp1
    iexists L₀, p.2
    isplitr
    · rw [hrl]; iunfold srvReqLogLb at HL0; iexact HL0
    ipureintro
    refine ⟨?_, ?_⟩
    · rw [hlv, ← hp1]; exact hp
    · rw [hx2, hmt, lease.grantTTL_idem]
  · itrivial

/-- (Probe P5; the restart contract's clause (G)) **The members' peer URLs at a committed log are the
boot log's** (`committed_peerURLs`, with the KV invariant). -/
theorem restart_peerURLs (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel)
    (hpre : γ.pre = []) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ A ={⊤}=∗
      ⌜∀ f, ((restModel (W64 0) γ.raft.boot A).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.raft.boot).lookup f).map apply.MemberM.peerURLs⌝ := by
  iintro - #Hinv #HA
  iapply committed_peerURLs γ A hpre $$ Hinv HA

/-- (#84 (ii), 2026-12-05) **The members at a committed log are voters** (`committed_voters`, with the KV
invariant): the restart contract's antecedent beside clause (G), which `Finalize`'s restart takes for the
cluster's lock invariant. -/
theorem restart_voters (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel)
    (hpre : γ.pre = []) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ A ={⊤}=∗
      ⌜membership.allVoters (restModel (W64 0) γ.raft.boot A).mem⌝ := by
  iintro - #Hinv #HA
  iapply committed_voters γ A hpre $$ Hinv HA

open srvApi mvcc.api in
/-- (The restart's store invariant; `srvApi.bootStore_holds`' restart form) **The store invariant at
the image's state**: the fresh store-state names moved to the image's history `kvModel A` and
compaction revision `c` (the history extends the boot's `[[], []]`), its witness the committed `A`,
its permit `c`'s, its receipt `New`'s. -/
theorem restartStore_holds (Hp : mvcc.api.persistent.law (GF := GF)) (kv : GoInterface)
    (γ : MvccName) (γr : ReadNames) (γs : KVSNames) (A : List EntryModel) (c : Int)
    (h0 : ([[], []] : mvcc.Log) <+: kvModel γr.kv A)
    (hk : mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A) ∧
      txn.NoDupKeysPerRev (kvModel γr.kv A)) (hc : c = crevOf γr.kv A) :
    isMvcc (GF := GF) kv γ ∗ mvccState γ (stAt (kvModel γr.kv A) c) ∗ newServerStoreFreshA γs ∗
      srvRLogLb γr.raft A ∗ (⌜c = -1⌝ ∨ kvCmpPermit γr.kv c) ∗ ⧖ (mvcc.logCh (kvModel γr.kv A))
      ={⊤}=∗ kvStoreInv kv γ γr false γs ∗ wSt γs (kvModel γr.kv A) c ∗ crOwn γs c := by
  haveI := Hp.1 kv γ
  rw [kvStoreInv_eq]
  iintro ⟨#Hm, Hs, Hf, #Hlb, #Hcp, #Hr⟩
  iunfold newServerStoreFreshA at Hf
  icases Hf with ⟨Hst, Hcr, Hsl, Hnl⟩
  imod (ghostVar_update (kvModel γr.kv A, (none : Option (List mvcc.Change))) γs.st _) $$ Hst with Hst
  imod (ghostVar_update c γs.cr _) $$ Hcr with Hcr
  imod (monoListAuthOwn_update (kvModel γr.kv A) h0) $$ Hsl with ⟨Hsl, -⟩
  imod (monoListAuthOwn_update (kvModel γr.kv A) h0) $$ Hnl with ⟨Hnl, -⟩
  ihave ⟨Hst, Hw1⟩ := (ghostVar_split_half γs.st 1 _).1 $$ Hst
  ihave ⟨Hcr, Hq⟩ := (ghostVar_split_half γs.cr 1 _).1 $$ Hcr
  ihave ⟨Hw2, Hc⟩ := (ghostVar_split_half γs.cr (1 : Qp).half _).1 $$ Hq
  ihave #Hnx : kvNx γr (kvModel γr.kv A) $$ []
  · iunfold kvNx
    iexists A
    iframe Hlb
    ipureintro; exact ⟨rfl, hk⟩
  imod inv_alloc kvsN ⊤ iprop(∃ σ : MvccState, mvccState γ σ ∗
    ghostVar γs.st (1 : Qp).half (σ.log, σ.pending) ∗ ghostVar γs.cr (1 : Qp).half σ.crev ∗
    monoListAuthOwn γs.slog 1 σ.log ∗ monoListAuthOwn γs.nlog 1 σ.notifiedLog ∗
    kvNx γr σ.log ∗ kvNx γr σ.notifiedLog ∗ ⧖ (mvcc.logCh σ.notifiedLog) ∗ crevOk γr σ.crev)
    $$ [Hs Hst Hcr Hsl Hnl] with #Hinv
  · inext
    iexists (stAt (kvModel γr.kv A) c)
    simp only [show (stAt (kvModel γr.kv A) c).log = kvModel γr.kv A from rfl,
      show (stAt (kvModel γr.kv A) c).crev = c from rfl,
      show (stAt (kvModel γr.kv A) c).pending = none from rfl,
      show (stAt (kvModel γr.kv A) c).notifiedLog = kvModel γr.kv A from rfl]
    iframe Hs Hst Hcr Hsl Hnl Hnx Hr
    iunfold crevOk
    iapply kvCpAt_of_log γr A c (by intro _; rw [hc]; exact Int.le_refl _) $$ [Hcp Hlb]
    iunfold kvCpOk
    iframe Hlb Hcp
  imodintro
  iunfold kvStoreInvG
  iunfold wSt
  iunfold wStQ
  iunfold crOwn
  iframe Hm Hinv Hw1 Hw2 Hc

open backend go_etcd_io.etcd.server.v3.storage in
/-- (Probe P7; no-mode N3 m5a amendment) **The image's auth buckets hold the start's auth state**
(`authBucketsAt srvAuthSt0`: `authUsers` and `authRoles` empty, the `auth` bucket's flag off and
revision `1`). Until the amendment `auth` was exactly `authBoot` (the rest model's). -/
theorem imageRestAt_auth (γk : KVNames) (bootLog : List EntryM) (i : w64)
    (L : List EntryModel) (D : Data) (h : imageRestAt γk bootLog i L D) :
    authBucketsAt srvAuthSt0 D ∧ (D.lookup go!"authUsers").getD ∅ = ∅ ∧
      (D.lookup go!"authRoles").getD ∅ = ∅ :=
  ⟨imageRestAt_authAt h, authBucketsAt_st0_empty (imageRestAt_authAt h)⟩

open backend go_etcd_io.etcd.server.v3.storage in
/-- (Probe P7; #89 step 3 P3, §4(e)2) **The image's alarm bucket is its log's alarm set's**, at every committed
log (`restModel_alarm`). -/
theorem imageRestAt_alarm (γk : KVNames) (bootLog : List EntryM) (i : w64)
    (L : List EntryModel) (D : Data) (h : imageRestAt γk bootLog i L D) :
    (D.lookup go!"alarm").getD ∅ = alarmBk (kvAlarms γk.c0 L) := by
  obtain ⟨f, -, hb⟩ := imageRestAt_rest h
  rw [hb go!"alarm" (by decide) (by unfold auth.authBkts; decide), restLeasesWith_lookup_other _ _ _ _ (by decide),
    restModel_alarm]
  rfl

open backend go_etcd_io.etcd.server.v3.storage in
/-- (Restart S6 B2, the post's `srvRest`) **The tracked buckets after the constructors at a restart
are the leased image's**: the backend's tracked buckets `rbData d.P D` with the constructors' writes
(the lessor's `lease` bucket created, the auth store's buckets at `authBoot`/`∅`/`∅`, the alarm
store's `alarmBk (kvAlarms …)`, `restore`'s, #89 step 3 P3) agree on every bucket with the image's rest state (`bkRestAtL`'s, at its TTLs `f`): the
constructors' writes are what the image already holds (`restModel_keep`: no committed entry changes
them), the other tracked buckets are the image's, the untracked ones absent from both. -/
theorem restartBk_eq (d : mvcc.KBReal) (D : Data) (c0 : w64) (bootLog : List EntryM)
    (L : List EntryModel) (f : w64 → w64) (ids : List w64)
    (hb : ∀ n ∈ mvcc.restBuckets,
      D.lookup n = (apply.restLeasesWith f ids (restModel c0 bootLog L)).bk.lookup n)
    (n : GoString) :
    ((((((rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)).insert go!"auth"
      authBoot).insert go!"authUsers" ∅).insert go!"authRoles" ∅).insert go!"alarm"
        (alarmBk (kvAlarms c0 L))).lookup n =
      (apply.restLeasesWith f ids (restModel c0 bootLog L)).bk.lookup n := by
  have hother : ∀ n, mvcc.leaseName ≠ n → go!"members" ≠ n → go!"cluster" ≠ n →
      go!"members_removed" ≠ n → go!"alarm" ≠ n →
      (apply.restLeasesWith f ids (restModel c0 bootLog L)).bk.lookup n = restBootBk.lookup n := by
    intro n h0 h1 h2 h3 h4
    rw [restLeasesWith_lookup_other _ _ _ _ h0, restModel_keep _ _ _ _ h1 h2 h3 h4]; rfl
  by_cases hn : n ∈ mvcc.restBuckets
  · have hn' := hn
    simp only [mvcc.restBuckets, List.mem_cons, List.not_mem_nil, or_false] at hn'
    rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- `lease`: present in the image
      have hp := restPresent_restLeasesWith f ids _ (restPresent_restModel c0 bootLog L)
        go!"lease" (by simp [restBootBk])
      rw [← hb _ hn] at hp ⊢
      simp only [GMap.lookup_insert_eq_iff]
      simp only [show (go!"alarm" = go!"lease") = False by decide,
        show (go!"authRoles" = go!"lease") = False by decide,
        show (go!"authUsers" = go!"lease") = False by decide,
        show (go!"auth" = go!"lease") = False by decide, if_false, if_true]
      cases h : D.lookup go!"lease" with
      | none => rw [h] at hp; cases hp
      | some x => rfl
    all_goals first
      | (rw [restLeasesWith_lookup_other _ _ _ _ (by decide), restModel_alarm,
          GMap.lookup_insert])
      | (rw [hother _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [restBootBk])
      | (rw [← hb _ hn]; simp only [GMap.lookup_insert_eq_iff]
         rw [rbData_real_lookup d D _ hn]; simp)
  · rw [hother n (fun h => hn (h ▸ by decide)) (fun h => hn (h ▸ by decide))
      (fun h => hn (h ▸ by decide)) (fun h => hn (h ▸ by decide)) (fun h => hn (h ▸ by decide))]
    have : d.P.RB n = false := by show decide (n ∈ mvcc.restBuckets) = false; simpa using hn
    simp only [mvcc.restBuckets, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hn
    simp [backend.rbData_lookup, this, restBootBk, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6,
      Ne.symm h7, Ne.symm h8]

open backend go_etcd_io.etcd.server.v3.storage in
/-- (m5a) `restartBk_eq` from the image's rest buckets but the auth ones (`bkRestAtNAL`'s): the
constructors' auth buckets are the model's boot ones whatever the image holds. -/
theorem restartBk_eqNA (d : mvcc.KBReal) (D : Data) (c0 : w64) (bootLog : List EntryM)
    (L : List EntryModel) (f : w64 → w64) (ids : List w64)
    (hb : ∀ n ∈ mvcc.restBuckets, ¬ auth.authBkts n →
      D.lookup n = (apply.restLeasesWith f ids (restModel c0 bootLog L)).bk.lookup n)
    (n : GoString) :
    ((((((rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)).insert go!"auth"
      authBoot).insert go!"authUsers" ∅).insert go!"authRoles" ∅).insert go!"alarm"
        (alarmBk (kvAlarms c0 L))).lookup n =
      (apply.restLeasesWith f ids (restModel c0 bootLog L)).bk.lookup n := by
  have hother : ∀ n, mvcc.leaseName ≠ n → go!"members" ≠ n → go!"cluster" ≠ n →
      go!"members_removed" ≠ n → go!"alarm" ≠ n →
      (apply.restLeasesWith f ids (restModel c0 bootLog L)).bk.lookup n = restBootBk.lookup n := by
    intro n h0 h1 h2 h3 h4
    rw [restLeasesWith_lookup_other _ _ _ _ h0, restModel_keep _ _ _ _ h1 h2 h3 h4]; rfl
  by_cases hn : n ∈ mvcc.restBuckets
  · have hn' := hn
    simp only [mvcc.restBuckets, List.mem_cons, List.not_mem_nil, or_false] at hn'
    rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- `lease`: present in the image
      have hp := restPresent_restLeasesWith f ids _ (restPresent_restModel c0 bootLog L)
        go!"lease" (by simp [restBootBk])
      rw [← hb _ hn (by simp [auth.authBkts])] at hp ⊢
      simp only [GMap.lookup_insert_eq_iff]
      simp only [show (go!"alarm" = go!"lease") = False by decide,
        show (go!"authRoles" = go!"lease") = False by decide,
        show (go!"authUsers" = go!"lease") = False by decide,
        show (go!"auth" = go!"lease") = False by decide, if_false, if_true]
      cases h : D.lookup go!"lease" with
      | none => rw [h] at hp; cases hp
      | some x => rfl
    all_goals first
      | (rw [restLeasesWith_lookup_other _ _ _ _ (by decide), restModel_alarm,
          GMap.lookup_insert])
      | (rw [hother _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [restBootBk])
      | (rw [← hb _ hn (by simp [auth.authBkts])]; simp only [GMap.lookup_insert_eq_iff]
         rw [rbData_real_lookup d D _ hn]; simp)
  · rw [hother n (fun h => hn (h ▸ by decide)) (fun h => hn (h ▸ by decide))
      (fun h => hn (h ▸ by decide)) (fun h => hn (h ▸ by decide)) (fun h => hn (h ▸ by decide))]
    have : d.P.RB n = false := by show decide (n ∈ mvcc.restBuckets) = false; simpa using hn
    simp only [mvcc.restBuckets, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hn
    simp [backend.rbData_lookup, this, restBootBk, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6,
      Ne.symm h7, Ne.symm h8]

open backend in
/-- (Restart S6 B2, the post's `srvRest`) **The apply thread's rest buckets at a restart**: at the
image's committed log `A` (`srvRest`'s), from the tracked buckets after the constructors
(`restartBk_eq`), the cluster's members at the image's, the objects' backend parts `H`, and, in a
cluster that grants leases, the lessor's live-set half, permits, requests and ever-set half; the
applied table's ids empty in a cluster that grants none (`hng`), so that `srvIds` is the table's. -/
theorem srvRest_restart (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (D : Data)
    (d : mvcc.KBReal) (M : auth.AuthMode) (hM : M = .off) (cl : Loc) (H : apply.RestM → IProp GF)
    (c0 : w64) (boot : List EntryM)
    (hRO : E.RO = srvRestOwnH M d.γB cl H) (hpre : γr.raft.pre = []) (hc0 : γr.kv.c0 = c0)
    (hboot : γr.raft.raft.boot = boot)
    -- (k0, ledger 2026-12-12) a restart's start index past the boot log (`lean`'s restart: `bootLen ≤ i`)
    (hk0 : boot.length ≤ k0)
    (HbkR : bkRestAtL γr.kv γr.raft.raft.boot (γr.raft.pre ++ A) D) (hmt : E.mt = γr.kv.lt.mt)
    (hng : E.lg = false → (appliedTable γr A).ids = []) :
    rbOwnIn d.γB (kitSet M)
        (((((((rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)).insert go!"auth"
          authBoot).insert go!"authUsers" ∅).insert go!"authRoles" ∅).insert go!"alarm" (alarmBk (kvAlarms c0 A)))) ∗
      (membership.clusterMem cl (restModel c0 boot A).mem ∗
        membership.clusterVerTie cl (restModel c0 boot A).bk) ∗
      -- (#89 piece E) the objects at the rest state's alarm bucket: whatever rest state has the log's alarm set
      (∀ r : apply.RestM, ⌜r.bk.lookup go!"alarm" = some (alarmBk (kvAlarms c0 A))⌝ -∗ H r) ∗
      apply.ltHalf E (appliedTable γr A).ids ∗ srvGrantIf E ∗ srvReqsIf E (appliedTable γr A) ∗
      (∃ U : List w64, apply.everOwn E U ∗ ⌜srvEverOk E A U⌝) ⊢ srvRestB E γr k0 A := by
  obtain ⟨f, hf, hb⟩ := HbkR
  have hT : srvIds E (appliedTable γr A).ids = (appliedTable γr A).ids := by
    unfold srvIds; cases h : E.lg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hng h).symm
    · rfl
  iintro ⟨Hrb, ⟨Hmem, Hvt⟩, HH, HL, #HG, #HQ, ⟨%U, HU, %HU⟩⟩
  iapply srvRestB_close
  iexists f
  rw [hT]
  isplitr
  · ipureintro; intro _; rw [hmt]; exact hf
  rw [hpre, List.nil_append] at hb ⊢
  rw [hc0, hboot] at hb ⊢
  rw [restModelAt_full _ _ _ _ hk0]
  iframe HL HG HQ
  isplitl [Hrb Hmem Hvt HH]
  · rw [hRO]
    unfold srvRestOwnH srvRestOwn
    isplitr [HH]
    rotate_left
    · iapply HH
      ipureintro
      rw [restLeasesWith_lookup_other _ _ _ _ (by decide), restModel_alarm]
    icases rbOwnIn_kit_rest M d.γB _ $$ Hrb with ⟨Hc, Hp⟩
    rw [apply.restLeasesWith_mem]
    iframe Hmem
    ihave Hvt := membership.clusterVerTie_mono cl (apply.clusterVerIn_restLeasesWith f _ _).2 $$ Hvt
    iframe Hvt
    have hbk := restartBk_eq d D c0 boot A f (appliedTable γr A).ids
      (by unfold appliedTable; rw [hpre, List.nil_append, hc0]; exact hb)
    isplitl [Hc]
    · iapply (rbOwnIn_congr d.γB _ _ _ (fun n _ => hbk n)).1 $$ Hc
    isplitl [Hp]
    · iapply (rbPart_congr d.γB _ _ _ (fun n _ => hbk n)).1 $$ Hp
    ipureintro
    exact ⟨restModel_memIdOk' _ _ _,
      restPresent_restLeasesWith _ _ _ (restPresent_restModel _ _ _)⟩
  iunfold srvEver
  iexists U
  iframe HU
  ipureintro; exact HU

open backend in
open backend in
/-- (m5a) **`srvRest_restart` at the merged model's table** (`srvRestMB`, any auth mode; the claim half apart): the image's rest
buckets but the auth ones (`bkRestAtNAL`), at `appliedTableM`. (Restart S6 B2, the post's `srvRest`) **The apply thread's rest buckets at a restart**: at the
image's committed log `A` (`srvRest`'s), from the tracked buckets after the constructors
(`restartBk_eq`), the cluster's members at the image's, the objects' backend parts `H`, and, in a
cluster that grants leases, the lessor's live-set half, permits, requests and ever-set half; the
applied table's ids empty in a cluster that grants none (`hng`), so that `srvIds` is the table's. -/
theorem srvRestM_restart (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (D : Data)
    (d : mvcc.KBReal) (M : auth.AuthMode) (cl : Loc) (H : apply.RestM → IProp GF)
    (c0 : w64) (boot : List EntryM)
    (hRO : E.RO = srvRestOwnH M d.γB cl H) (hpre : γr.raft.pre = []) (hc0 : γr.kv.c0 = c0)
    (hboot : γr.raft.raft.boot = boot)
    -- (k0, ledger 2026-12-12) a restart's start index past the boot log (`lean`'s restart: `bootLen ≤ i`)
    (hk0 : boot.length ≤ k0)
    (HbkR : bkRestAtNAL E.mt (appliedTableM γr A) γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A) D)
    (hng : E.lg = false → (appliedTableM γr A).ids = []) :
    rbOwnIn d.γB (kitSet M)
        (((((((rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)).insert go!"auth"
          authBoot).insert go!"authUsers" ∅).insert go!"authRoles" ∅).insert go!"alarm" (alarmBk (kvAlarms c0 A)))) ∗
      (membership.clusterMem cl (restModel c0 boot A).mem ∗
        membership.clusterVerTie cl (restModel c0 boot A).bk) ∗
      -- (#89 piece E) the objects at the rest state's alarm bucket: whatever rest state has the log's alarm set
      (∀ r : apply.RestM, ⌜r.bk.lookup go!"alarm" = some (alarmBk (kvAlarms c0 A))⌝ -∗ H r) ∗
      apply.ltHalf E (appliedTableM γr A).ids ∗ srvGrantIf E ∗ srvReqsIf E (appliedTableM γr A) ∗
      (∃ U : List w64, apply.everOwn E U ∗ ⌜srvEverOk E A U⌝) ⊢ srvRestMB E γr k0 A := by
  obtain ⟨f, hf, hb⟩ := HbkR
  have hT : srvIds E (appliedTableM γr A).ids = (appliedTableM γr A).ids := by
    unfold srvIds; cases h : E.lg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hng h).symm
    · rfl
  iintro ⟨Hrb, ⟨Hmem, Hvt⟩, HH, HL, #HG, #HQ, ⟨%U, HU, %HU⟩⟩
  iapply srvRestMB_close
  iexists f
  rw [hT]
  isplitr
  · ipureintro; intro _; exact hf
  rw [hpre, List.nil_append] at hb ⊢
  rw [hc0, hboot] at hb ⊢
  rw [restModelAt_full _ _ _ _ hk0]
  iframe HL HG HQ
  isplitl [Hrb Hmem Hvt HH]
  · rw [hRO]
    unfold srvRestOwnH srvRestOwn
    isplitr [HH]
    rotate_left
    · iapply HH
      ipureintro
      rw [restLeasesWith_lookup_other _ _ _ _ (by decide), restModel_alarm]
    icases rbOwnIn_kit_rest M d.γB _ $$ Hrb with ⟨Hc, Hp⟩
    rw [apply.restLeasesWith_mem]
    iframe Hmem
    ihave Hvt := membership.clusterVerTie_mono cl (apply.clusterVerIn_restLeasesWith f _ _).2 $$ Hvt
    iframe Hvt
    have hbk := restartBk_eqNA d D c0 boot A f (appliedTableM γr A).ids hb
    isplitl [Hc]
    · iapply (rbOwnIn_congr d.γB _ _ _ (fun n _ => hbk n)).1 $$ Hc
    isplitl [Hp]
    · iapply (rbPart_congr d.γB _ _ _ (fun n _ => hbk n)).1 $$ Hp
    ipureintro
    exact ⟨restModel_memIdOk' _ _ _,
      restPresent_restLeasesWith _ _ _ (restPresent_restModel _ _ _)⟩
  iunfold srvEver
  iexists U
  iframe HU
  ipureintro; exact HU

/-- (Restart S6 B2, the post's `srvRest`) **The applied table's requests from the restarted lessor's
records** (`NewLessor`'s `leaseReqIs` of each record, at the table's request): every lease of the table
is a record's (`hperm`), its request the table's (`tableReq_of_mem`). -/
theorem srvReqs_of_recs (E : apply.AEnv GF) (T : LeaseTable) (recs : List (w64 × w64 × w64))
    (hn : T.ids.Nodup) (hperm : (recs.map (·.1)).Perm T.ids) :
    ([∗list] x ∈ recs, lease.leaseReqIs (mvcc.api.mvccLeases E.γ) x.1 (tableReq T x.1)) ⊢
      srvReqs E T := by
  iintro #H
  iunfold srvReqs
  iintro !> %p %hp
  have hm : p.1 ∈ recs.map (·.1) := hperm.symm.subset (List.mem_map.2 ⟨p, hp, rfl⟩)
  obtain ⟨x, hx, hx1⟩ := List.mem_map.1 hm
  ihave #Hx := BigSepL.bigSepL_mem
    (Φ := fun x : w64 × w64 × w64 => lease.leaseReqIs (mvcc.api.mvccLeases E.γ) x.1 (tableReq T x.1))
    hx $$ H
  have h1 : x.1 = p.1 := hx1
  rw [h1, tableReq_of_mem hn hp] at *
  iexact Hx

/-- (Restart S6 B2, the post's `srvApRes`) **The members' bounds at a restart**: `srvMemOk` at the
committed log `A` from a first start's (`srvMemOk_boot`), the members' ids at `A` the boot's (the
peer URLs at `A` the boot's, `restart_peerURLs`, give the same ids). -/
theorem srvMemOk_of_keys (γs : ServerRaftNames) (c0 : w64) {k0 : Nat} (A : List EntryModel)
    (hk0 : γs.raft.boot.length ≤ k0) (h0 : srvMemOk γs c0 k0 [])
    (hk : ∀ f, ((restModel c0 γs.raft.boot (γs.pre ++ A)).mem.lookup f).isSome =
      ((restModel c0 γs.raft.boot (γs.pre ++ [])).mem.lookup f).isSome) :
    srvMemOk γs c0 k0 A := by
  unfold srvMemOk srvMemCover at *
  simp only [restModelAt_full _ _ _ _ hk0] at *
  exact ⟨fun k h => h0.1 k (by rw [← hk]; exact h), h0.2.1,
    fun _ k h => by rw [hk]; exact h0.2.2 (Nat.le_trans hk0 (Nat.le_max_left _ _)) k h⟩

/-- (Restart S6 B2, P3) **The indices at a restart**: `srvIndices_allocM`'s at the mode off, the apply
thread's ghost applied index at the image's `i` (`uint.Z i = |A|`), its log `kvModel A`'s (Go's
atomic fields still `0`: `run` sets them, and the invariant asks only `v ≤ a`); (no-mode N3 m5a) the auth
state at `i` published (`appliedPubM`, `appliedPubM_restart`), as `srvIndices_allocM`'s at `0`. -/
theorem srvIndices_allocR (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (Ec : CoPset)
    (A : List EntryModel) (i : w64) (hai : γr.raft.ai0 = W64 0) (hi : uint.Z i = A.length) (c : w64)
    (hc : uint.Z (kvClaim γr.kv A) ≤ uint.Z c) :
    ⊢ sync.atomic.ownUint64 (srvAppliedIndexAddr s) (DFrac.own 1) (W64 0) -∗
      sync.atomic.ownUint64 (srvCommittedIndexAddr s) (DFrac.own 1) (W64 0) -∗
      sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) (W64 0) -∗
      monoNatAuthOwn γr.applied 1 0 -∗ monoNatAuthOwn γr.committed 1 0 -∗
      ghostMapAuth γr.logs 1 (∅ : GMap w64 mvcc.Log) -∗ ghostVar γr.pend 1 false -∗
      srvApi.kvLogLb E.γs (kvModel γr.kv A) -∗ srvRLogLb γr.raft A -∗ appliedPubM E γr i -∗
      dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c ={Ec}=∗
      srvAppliedInvM s E γr ∗ srvAppliedOwn γr i ∗ appliedLogAt γr i (kvModel γr.kv A) ∗
      srvCommittedInv s γr ∗ srvCommittedOwn γr (W64 0) ∗
      inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) := by
  iintro Hai Hci Hti Hap Hcm Hlogs Hpend #Hcert #HL #Hpub Hcl
  have h0 : uint.nat (W64 0) = 0 := rfl
  -- (#90 S7b, pg34) T3′'s floor at the image's `i`: its log `A` claims at most `loadLeaseClaim`'s `c`
  have hAs : A.length < 2 ^ 64 := by have := uint_nat_eq i; word
  ihave Hfl := appliedFloor_init E γr i c A
    (by rw [hai, hi]; have h00 : uint.Z (W64 0) = 0 := rfl; omega) hAs hc $$ [Hcl]
  · iframe Hcl HL
  imod (mono_nat_own_update (uint.nat i) (Nat.zero_le _)) $$ Hap with ⟨Hap, -⟩
  icases buildMonoNatHalves γr.applied (uint.nat i) $$ Hap with ⟨Hap1, Hap2⟩
  icases buildMonoNatHalves γr.committed 0 $$ Hcm with ⟨Hcm1, Hcm2⟩
  icases buildGhostVarHalves γr.pend false $$ Hpend with ⟨Hp1, Hp2⟩
  imod ghost_map_insert_persist i (kvModel γr.kv A) (GMap.lookup_empty _) $$ Hlogs with ⟨Hlogs, #Hlog0⟩
  imod inv_alloc srvN Ec (iprop(∃ t : w64,
      sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t)) $$ [Hti] with #Hterm
  · inext; iexists W64 0; iexact Hti
  imod inv_alloc srvN Ec (iprop(∃ v : w64,
      sync.atomic.ownUint64 (srvCommittedIndexAddr s) (DFrac.own 1) v ∗
      monoNatAuthOwn γr.committed (1 : Qp).half (uint.nat v) ∗
      (∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜uint.Z v ≤ uint.Z γr.raft.ai0 + L.length⌝)))
    $$ [Hci Hcm1] with #Hcinv
  · inext
    iexists W64 0
    rw [h0]
    iframe Hci Hcm1
    iexists A
    iframe HL
    ipureintro; rw [hai]; word
  imod inv_alloc srvN Ec (srvAppliedBodyM s E γr)
    $$ [Hai Hap1 Hlogs Hp1 Hfl] with #Hainv
  · inext
    iunfold srvAppliedBodyM
    iexists W64 0, i, kvModel γr.kv A, (∅ : GMap w64 mvcc.Log).insert i (kvModel γr.kv A), false
    iframe Hai Hap1 Hlogs Hp1 Hcert Hfl
    isplitr
    · ipureintro
      refine ⟨by simp, ?_, ?_⟩
      · intro k L' hk
        rw [GMap.lookup_insert_Some] at hk
        rcases hk with ⟨rfl, -⟩ | ⟨-, hk⟩
        · left; exact Int.le_refl _
        · simp at hk
      · intro k k' L1 L2 h1 h2 _
        rw [GMap.lookup_insert_Some] at h1 h2
        rcases h1 with ⟨-, rfl⟩ | ⟨-, h1⟩
        · rcases h2 with ⟨-, rfl⟩ | ⟨-, h2⟩
          · exact List.prefix_refl _
          · simp at h2
        · simp at h1
    isplitr
    · iunfold appliedLogAt; iexact Hlog0
    iapply (kvLogsPubM_iff E γr _ _).2
    isplitl
    · iunfold kvLogsOkM
      iexists A
      iframe HL
      ipureintro
      intro k L' hk
      rw [GMap.lookup_insert_Some] at hk
      rcases hk with ⟨rfl, rfl⟩ | ⟨-, hk⟩
      · refine ⟨A, List.prefix_refl _, ?_, rfl⟩
        rw [hai, hi]; word
      · simp at hk
    iexact Hpub
  imodintro
  unfold srvAppliedInvM srvCommittedInv srvAppliedOwn srvCommittedOwn
  iframe Hainv Hcinv Hterm
  rw [h0]
  iframe Hap2 Hp2 Hcm2
  iunfold appliedLogAt; iexact Hlog0

/-- (Restart S6 B2, P3) **The certificates' invariant at a restart**: `kvCertInv_alloc`'s, its bound
`hi` the image's KV model's length, the model certified (its certificate at its length). -/
theorem kvCertInv_allocR (γs : ServerRaftNames) (γk : KVNames) (E : CoPset) (A : List EntryModel)
    (h2 : 2 ≤ γk.log0.length) (hlen : (kvModel γk A).length < 2 ^ 63) :
    ⊢ ghostMapAuth (GF := GF) γk.cok 1 (∅ : GMap w64 mvcc.Log) -∗
      ghostVar γk.hi (1 : Qp).half (kvModel γk A).length -∗ srvRLogLb γs A ={E}=∗
      kvCertInv γs γk ∗ kvCert γk (kvModel γk A) := by
  iintro HC Hhi #HL
  imod ghost_map_insert_persist (W64 ((kvModel γk A).length : Int)) (kvModel γk A)
    (GMap.lookup_empty _) $$ HC with ⟨HC, #Hc⟩
  imod inv_alloc kvcN E iprop(∃ (C : GMap w64 mvcc.Log) (hi : Nat) (Lb : List EntryModel),
    ghostMapAuth γk.cok 1 C ∗ ghostVar γk.hi (1 : Qp).half hi ∗ srvRLogLb γs Lb ∗
    ⌜certMapOk γk C hi Lb ∧ 2 ≤ γk.log0.length⌝) $$ [HC Hhi] with #Hinv
  · inext
    iexists _, (kvModel γk A).length, A
    iframe HC Hhi HL
    ipureintro
    refine ⟨?_, h2⟩
    intro n l hn
    rw [GMap.lookup_insert_Some] at hn
    rcases hn with ⟨rfl, rfl⟩ | ⟨-, hn⟩
    · exact ⟨Nat.le_refl _, rfl, hlen, A, List.prefix_refl _, rfl⟩
    · simp at hn
  imodintro
  iunfold kvCertInv
  iframe Hinv
  iunfold kvCert
  iright; iexact Hc

/-- A snapshot's read-only conf state at a non-null pointer, as `epCsVoters` takes it
(`epCsOk_of_csOptA`'s third case). -/
theorem csPts_of_csOptA (p : Loc) (c : ConfStateM) (hp : p ≠ null) :
    ⊢ csOptA (GF := GF) p DFrac.discard c -∗ csPts p DFrac.discard c false := by
  iintro H
  iunfold csOptA at H
  icases H with (⟨%Hn, -⟩ | #H | #H)
  · exact absurd Hn hp
  · iexact H
  · iunfold csPts at H
    icases H with ⟨%sv, %sl, %so, %sn, %pa, H⟩
    iNamed H
    iunfold csPts
    iexists sv, sl, so, sn, pa
    simp only [named]
    iframe HV Hv HL Hl HO Ho HN Hn HA cA Hpb
    ipureintro; exact ⟨Hnn, fun h => by cases h⟩

/-- (Restart S6 B2, P3) **The restarted storage's snapshot, once** (`rnSnapOnce_of_tok`'s restart
form): `MemoryStorage.Snapshot()` on the storage `bootstrap` rebuilt from the WAL's records `σ`, not yet
opened for writes (`memSnapNone γs (walSnapCS σ cs)`, `NodeStartSpecR`'s post: nothing writes the
storage's snapshot before `run` reads it), answers exactly the records' snapshot `walSnapCS σ cs`: the
index `σ.b = |A.take σ.b|`, the base's term, the conf state `cs` the voters' (`epCsAt`); the writers'
`memSnapLb γs 0` once opened (`memSnapNone_open`). (Restart S6 B2, 2026-11-14: restated once raft's
token was generalized to the attached snapshot, approved by etcd-grove-81; until then over the
records' certificate and the server's log, from which the exact answer did not follow.) -/
theorem restart_snapOnceR [MemStorReg GF] (wp_Snapshot : MemoryStorage.Snapshot.spec (GF := GF) (hG := hG))
    (E : RNEnv GF) (γ : RNNames GF) (r ms0 : Loc) (γs : MemStorNames) (σ : StorContents)
    (cs : ConfStateM) (γr : ServerRaftNames) (A : List EntryModel) (Hms0 : γ.ms = ms0) (hboot : γ.snap0 = σ.b)
    (hb : σ.b ≤ A.length)
    -- (I-N; member-start lead 15) the records' conf state the applied members' at `A` from the node's `k0` boot
    -- members (inside the boot batch the recovered prefix, `bootConfRows_of_image`; past it the voters)
    (hcs : confStateIs cs (Membership.simple (srvMemIds (W64 0) γr.raft.boot γ.k0 (γr.pre ++ A))))
    (hsz : GMap.size (srvMemIds (W64 0) γr.raft.boot γ.k0 (γr.pre ++ A)) ≤ 2 ^ 20) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
      isRaftNode E γ r -∗ srvAttachedMem ms0 γs γ.node.cl γ.key E.γr.cursor γ.nl γ.snap0 -∗ memSnapNone γs (walSnapCS σ cs) -∗ monoNatAuthOwn E.γr.cursor 1 0 -∗
      ∃ ms : Loc, rnRaftStorageAddr r ↦□ ms ∗
        rnSnapOnceR (MemStorReg.memStorRegName (GF := GF)) γ.node.cl γ.key ms γs
          (W64 (A.take σ.b).length) σ.base.term' γr γ.k0 A E.γr.cursor γ.nl γ.snap0 := by
  subst Hms0
  iintro #Hpkg #Hrn #Hinv Hnone Hcursor
  ihave #Hinv0 := Hinv
  iunfold srvAttachedMem at Hinv
  icases Hinv with ⟨%pin, -, -, #Hinv⟩
  iunfold memStorInvT at Hinv
  ihave #Hrn' := Hrn
  iunfold isRaftNode at Hrn'
  iNamed Hrn'
  subst Hmsγ
  iexists γ.ms
  iframe Hms
  iunfold rnSnapOnceR
  iintro %Φ HΦ
  ihave #Hraft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #Hinit := isInitialized_access $$ Hraft
  iunfold isInitialized at Hinit
  iNamed Hinit
  ihave #Hc0 := memCompacted_zero (GF := GF) γs
  iapply wp_fupd
  wp_apply wp_Snapshot γ.ms γs (memStorJT γ.node.cl γ.key (srvStoredOrigin γ.node.cl E.γr.cursor pin γ.snap0)) none 0 (some (walSnapCS σ cs)) _
    $$ [$Hraft $Hc0 Hnone $ErrSnapUnavail] as %snap %err ⟨Hnone, %Herr, %sv, Hw, %Hsv, -⟩
  · isplitr [Hnone]
    · iapply memStorAt_none_intro $$ Hinv
      iempintro
    simp only; iexact Hnone
  imod ownSnapW_persist $$ Hw with ⟨%pm, %pc, %Hnn, #Hsn, #Hpm, #Hpc, #Hcs⟩
  have Hsv0 := Hsv.2 _ rfl
  subst Hsv0
  subst Herr
  imod memSnapNone_open γs (walSnapCS σ cs) $$ Hnone with #Hlb
  imodintro
  have hidx : (walSnapCS σ cs).Metadata'.Index' = W64 (A.take σ.b).length := by
    have hl : (A.take σ.b).length = σ.b := by simp; omega
    rw [hl]
    show σ.base.index' = W64 σ.b
    unfold StorContents.b; simp
  iapply HΦ $$ %snap %pm %pc %(walSnapCS σ cs) [] Hsn Hpm Hpc [] [] [] [] Hcursor
  · ipureintro
    refine ⟨hidx, rfl, Hnn.1, Hnn.2, ?_⟩
    rw [← hidx, walSnapCS_index, hboot]
    exact Nat.le_refl _
  · iapply (epCsOk_of_csOptA _ (walSnapCS σ cs).Metadata'.ConfState'
      (by simpa [walSnapCS] using csIdCount_simple_le cs _ hcs hsz)) $$ Hcs
  · iunfold epCsAt; iright
    iunfold epCsIs
    iexists (walSnapCS σ cs).Metadata'.ConfState'
    isplitl []
    · iapply csPts_of_csOptA pc (walSnapCS σ cs).Metadata'.ConfState' Hnn.2 $$ Hcs
    ipureintro; exact hcs
  · imodintro; iapply memSnapLb_mono γs _ 0 (Nat.zero_le _) $$ Hlb
  · iexact Hinv0

end lemmas

end EtcdGrove
end Perennial
