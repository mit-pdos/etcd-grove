/-
**The backend's claim key and the claim ghost** (lease timing S5 stage B, #90, the claim tie's ghost, piece 1,
ledger 2026-12-07): the two `sorry`s of the piece, both "claim tie step 4 (backend claim key)". The claim
`ApplyLeasePrimary` reads under the batch lock, and the claim `loadLeaseClaim` loads at boot and after a
snapshot, are the claim the ghost names: (a) `srvClaimKey_tie`, the claim under the batch lock is the ghost's;
(b) `srvClaimLoad_tie`, the claim a loaded backend holds is the claim of its log `A₀` (`srvClaimM γr A₀`),
`A₀` pinned by the backend's stored consistent index (`metaIs D m`, `m.1 = ai0 + |A₀|`) and `srvRLogLb γr.raft A₀`
(ledger 2026-12-07, the helper (b) decision). Step 4 of the claim tie proves it from an invariant of the backend's
`Meta` key `leasePrimaryClaim` (the backend's claim record is the claim ghost's, and a loaded backend's that of its
ghost log), which replaces this file.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindexAny
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadLeasePrimaryClaim
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadLeasePrimaryClaim
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeRange
public import Spec.encoding.binary.bigEndian__Uint64
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BackendBridge

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-! ## The claim key's bytes, read (claim tie step 4, slice A1; ledger 2026-12-08, "Step 4, before → after") -/

-- `claimNum`, `claimNum_enc`: in `CindexBackend.lean` (the batch lock's resource names them).

/-- A put of the claim key keeps the meta keys. -/
theorem metaIs_put_claim {S : backend.Data} {m : MetaCI} {v : GoString} (h : metaIs S m) :
    metaIs (S.insert go_etcd_io.etcd.server.v3.storage.schema.metaName
      ((backend.bktOf S go_etcd_io.etcd.server.v3.storage.schema.metaName).insert
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes v)) m := by
  unfold metaIs at *
  constructor
  · rw [backend.dget_put, if_neg (fun h' => absurd h'.2 (by decide))]; exact h.1
  · rw [backend.dget_put, if_neg (fun h' => absurd h'.2 (by decide))]; exact h.2

/-- A put of the claim key keeps the raft-term key. -/
theorem metaRaftTermOf_put_claim (S : backend.Data) (v : GoString) :
    metaRaftTermOf (S.insert go_etcd_io.etcd.server.v3.storage.schema.metaName
      ((backend.bktOf S go_etcd_io.etcd.server.v3.storage.schema.metaName).insert
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes v)) = metaRaftTermOf S := by
  unfold metaRaftTermOf
  rw [backend.dget_put, if_neg (fun h' => absurd h'.2 (by decide))]

section claimval
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The values of a read of one key whose stored bytes are `v`** (`svValsA` with the bytes): none for `none`,
else the first readable while `Tok` is held, at `v`'s bytes. -/
def svValsV (Tok : IProp GF) (vs : GoSlice) (v : Option GoString) : IProp GF :=
  iprop(∃ ss : List GoSlice, vs ↦*□ ss ∗ (⌜v = none ∧ ss = []⌝ ∨
    ∃ (bs : GoString) (s : GoSlice) (rest : List GoSlice), ⌜v = some bs ∧ ss = s :: rest⌝ ∗
      □ (Tok -∗ ∃ dq : DFrac, s ↦*{dq} bs ∗ (s ↦*{dq} bs -∗ Tok))))

instance svValsV_persistent (Tok : IProp GF) (vs : GoSlice) (v : Option GoString) :
    Persistent (svValsV Tok vs v) := by
  unfold svValsV; infer_instance

/-- **`claimRangeSpec` at the stored bytes `v`**: the read of the claim key returns `v` (`svValsV`). -/
def claimRangeSpecV (r : GoInterfaceOk) (Tok : IProp GF) (v : Option GoString) : IProp GF :=
  iprop(∀ (b : GoInterface) (key : GoSlice) (Φ : val → IProp GF),
    globalAddr go_etcd_io.etcd.server.v3.storage.schema.Meta ↦□ b -∗ key ↦*□ go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes -∗ Tok -∗
    (∀ (ks vs : GoSlice), svValsV Tok vs v ∗ Tok -∗ Φ (PairV #ks #vs)) -∗
    WP (App (App (App (App (Val #(methods r.ty go!"UnsafeRange" r.v)) (Val #b)) (Val #key))
          (Val #(slice.nil))) (Val #(W64 0))) {{ Φ }})

/-- (claim tie step 4, A3, ledger 2026-12-08) **`rt` is a `ReadTx` whose claim reads return `v`**
(`metaReadTxAny`'s, with the claim key's read at the stored bytes `v`, `claimRangeSpecV`): `RLock` takes `RT`
and gives a token `Tok` under which the claim key reads `v`, `RUnlock` takes `Tok` back for `RT`. -/
def claimReadTxV (rt : GoInterfaceOk) (RT : IProp GF) (v : Option GoString) : IProp GF :=
  iprop(□ ({{ RT }} (App (Val #(methods rt.ty go!"RLock" rt.v)) (Val #()))
    {{ RET #(); ∃ Tok : IProp GF, Tok ∗ □ claimRangeSpecV rt Tok v ∗
        □ ({{ Tok }} (App (Val #(methods rt.ty go!"RUnlock" rt.v)) (Val #())) {{ RET #(); RT }}) }}))

instance claimReadTxV_persistent (rt : GoInterfaceOk) (RT : IProp GF) (v : Option GoString) :
    Persistent (claimReadTxV rt RT v) := by
  unfold claimReadTxV; infer_instance

end claimval

section claimvalp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- I-L. **The batch transaction's read of the claim key, at its bytes** (`ApplyLeasePrimary.bt_claimRange` with the
value): holding the lock at `st` (the token, unchanged), the read returns `dget st.S Meta claimKey`. -/
theorem bt_claimRangeV [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (PrW : GMap GoString backend.BktData → IProp GF) (b t : Loc) (st : backend.BSess) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackend γ P W Pk b PrW ∗ backend.bF go!"batchTx" b ↦□ t ⊢
      □ claimRangeSpecV ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #t⟩
        (backend.batchLocked γ P b st)
        (backend.dget st.S mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩
  imodintro
  unfold claimRangeSpecV
  iintro %bk %key %Φ #HM #Hkey Hl HΦ
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (hUR γ P W Pk PrW b t st bk mvcc.metaBI key slice.nil go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes [] DFrac.discard
      DFrac.discard (W64 0) (by simp) false)
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hnil] as %ks %vs ⟨Hl, -, -, Hout, #Hcap⟩
  irevert Hout
  rw [backend.cursorRange_single _ _ _ (backend.bktEnts_sorted _), backend.lastVal_bktEnts]
  split
  next v hv =>
    iintro Hout
    imod backend.kvsOutRd_single _ st.nm st.tx ks vs go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes v $$ Hout
      with ⟨%ksl, %vsl, -, -, #Hv, #Hrv1⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hl]
    · have hd : backend.dget st.S mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = some v := by
        rw [backend.dget_bktOf]; exact hv
      rw [hd]; unfold svValsV
      iexists [vsl]
      iframe Hv
      iright
      iexists v, vsl, []
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      iintro !> Hl
      ihave Hc := Hcap $$ %vsl %v %st Hrv1 Hl
      ihave Hc2 := Hc $$ []
      · ipureintro; exact ⟨rfl, rfl⟩
      icases Hc2 with ⟨%dq, Hs, Hcl⟩
      iexists dq
      iframe Hs
      iexact Hcl
    · iexact Hl
  next hv =>
    iintro Hout
    imod backend.kvsOutRd_nil _ st.nm st.tx ks vs $$ Hout with ⟨-, #Hv⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hl]
    · have hd : backend.dget st.S mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = none := by
        rw [backend.dget_bktOf]; exact hv
      rw [hd]; unfold svValsV
      iexists []
      iframe Hv
      ileft
      ipureintro; exact ⟨rfl, rfl⟩
    · iexact Hl

/-- **`UnsafeReadLeasePrimaryClaim` at the stored bytes `v`** (the value form of its spec): the claim it returns
(`claimOf index ok`) is `claimNum v`, and so is the index (the named results start at `0`). -/
theorem UnsafeReadLeasePrimaryClaim_val (hU : binary.bigEndian.Uint64.spec (GF := GF) (hG := hG)) :
    ∀ (r : GoInterfaceOk) (Tok : IProp GF) (v : Option GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        □ claimRangeSpecV r Tok v ∗ Tok }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadLeasePrimaryClaim))
        (Val #(GoInterface.ok r)))
    {{ (index member : w64) (ok : Bool), RET (PairV (PairV #index #member) #ok);
        ⌜index = claimNum v ∧ claimOf index ok = claimNum v⌝ ∗ Tok }} := by
  intro r Tok v
  wp_start as ⟨#Hcl, HT⟩
  ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨⟨%mb, #Hmb, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨%lk, #Hlk, #Hlkb⟩⟩
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #HbeI := encoding.binary.isInit_access $$ Hbin
  icases HbeI with ⟨-, #Hbeg, -⟩
  unfold claimRangeSpecV
  wp_auto
  wp_bind (App (App (App (App (Val #(methods r.ty go!"UnsafeRange" r.v)) (Val #mb)) (Val #lk))
    (Val #(slice.nil))) (Val #(W64 0)))
  iapply Hcl $$ %mb %lk %_ Hmb Hlkb HT
  iintro %ks %vs ⟨#Hvs, HT⟩
  (try wp_auto)
  unfold svValsV
  icases Hvs with ⟨%ss, #Hss, (⟨%hv, %h⟩ | ⟨%bs0, %s, %rest, ⟨%hv, %h⟩, #Hacc⟩)⟩
  · -- no value: `len(vs) == 0`
    subst h hv
    ihave %Hlen := ownSlice_len _ _ _ $$ Hss
    have hl : vs.len = W64 0 := by simp only [List.length_nil] at Hlen; word
    wp_if_destruct
    · iapply HΦ; iframe HT; ipureintro; exact ⟨rfl, rfl⟩
    · exact absurd hl Hif
  · subst h hv
    ihave %Hlen := ownSlice_len _ _ _ $$ Hss
    have h0 : (0 : Int) ≤ sint.Z (W64 0) := by decide
    have hlt : sint.Z (W64 0) < sint.Z vs.len := by simp only [List.length_cons] at Hlen; word
    wp_if_destruct
    · simp only [List.length_cons] at Hlen; word
    (try wp_auto)
    -- the value's length, read once
    icases Hacc $$ HT with ⟨%dq0, Hs0, Hback0⟩
    ihave %Hsl0 := ownSlice_len _ _ _ $$ Hs0
    ihave HT := Hback0 $$ Hs0
    rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨h0, hlt⟩ : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z vs.len))]
    wp_apply wp_load_slice_index vs (sint.Z (W64 0)) (s :: rest) DFrac.discard s h0 $$ [Hss] as _
    · iframe Hss; ipureintro; rfl
    (try wp_auto)
    wp_if_destruct
    · -- a 16-byte value: decoded
      have h16 : s.len = W64 16 := by simpa using Hif
      icases Hacc $$ HT with ⟨%dq, Hs, Hback⟩
      ihave %Hsl := ownSlice_len _ _ _ $$ Hs
      ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
      have hlenZ : sint.Z s.len = 16 := by rw [h16]; decide
      have hbl : bs0.length = 16 := by
        have h := Hsl.1; rw [h16] at h; exact h.trans (by decide)
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨h0, hlt⟩ : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z vs.len))]
      wp_apply wp_load_slice_index vs (sint.Z (W64 0)) (s :: rest) DFrac.discard s h0 $$ [Hss] as _
      · iframe Hss; ipureintro; rfl
      (try wp_auto)
      -- `vs[0][:8]`
      have h8z : sint.Z (W64 8) = 8 := by decide
      have Hsb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 8) ∧ sint.Z (W64 8) ≤ sint.Z s.cap :=
        ⟨by decide, by decide, by have := Hwf.2; rw [hlenZ] at this; rw [h8z]; omega⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true Hsb0)]
      icases (ownSlice_slice (W64 0) (W64 8) s dq bs0 ⟨by decide, by decide, by rw [hlenZ, h8z]; decide⟩).1
        $$ Hs with ⟨H0, H1, H2⟩
      rw [show sint.nat (W64 0) = 0 by decide, show sint.nat (W64 8) = 8 by decide]
      have hl1 : (subslice 0 8 bs0).length = 8 := by simp [subslice, hbl]
      have hl2 : (bs0.drop 8).length = 8 := by simp [hbl]
      rw [← List.append_nil (subslice 0 8 bs0)]
      (try wp_auto)
      wp_apply (hU _ (slice.slice s w8 (W64 0) (W64 8)) (subslice 0 8 bs0) [] dq hl1) $$ [$H1] as H1
      (try wp_auto)
      -- `vs[0][8:]`
      rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨h0, hlt⟩ : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z vs.len))]
      wp_apply wp_load_slice_index vs (sint.Z (W64 0)) (s :: rest) DFrac.discard s h0 $$ [Hss] as _
      · iframe Hss; ipureintro; rfl
      (try wp_auto)
      have Hsb8 : 0 ≤ sint.Z (W64 8) ∧ sint.Z (W64 8) ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap :=
        ⟨by decide, by rw [hlenZ, h8z]; decide, Hwf.2⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true Hsb8)]
      rw [← List.append_nil (bs0.drop 8)]
      (try wp_auto)
      wp_apply (hU _ (slice.slice s w8 (W64 8) s.len) (bs0.drop 8) [] dq hl2) $$ [$H2] as H2
      (try wp_auto)
      simp only [List.append_nil]
      ihave Hs := (ownSlice_slice (W64 0) (W64 8) s dq bs0 ⟨by decide, by decide, by rw [hlenZ, h8z]; decide⟩).2
        $$ [H0 H1 H2]
      · rw [show sint.nat (W64 0) = 0 by decide, show sint.nat (W64 8) = 8 by decide]
        iframe H0 H1 H2
      ihave HT := Hback $$ Hs
      iapply HΦ
      iframe HT
      ipureintro
      have hsub : subslice 0 8 bs0 = bs0.take 8 := by simp [subslice]
      simp only [claimOf, claimNum, hbl, ↓reduceIte, hsub, _root_.and_self]
    · -- `len(vs[0]) != 16`: no claim
      (try wp_auto)
      iapply HΦ
      iframe HT
      ipureintro
      have hne : bs0.length ≠ 16 := by
        intro h; apply Hif
        have h1 := Hsl0.1
        rw [h] at h1
        word
      simp only [claimOf, claimNum, hne, ↓reduceIte, Bool.false_eq_true, _root_.and_self]

end claimvalp

section tie
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- **The backend's claim key holds the claim ghost** (claim tie step 4, ledger 2026-12-08, "Step 4, before →
after": restated over the server's backend, no longer any reader): `schema.UnsafeReadLeasePrimaryClaim`, through a
reader whose claim read returns the bytes the data `S` stores (`claimRangeSpecV`, the batch transaction's under the
lock at `S`: `bt_claimRangeV`), with the batch lock's half of the backend's claim ghost at `S`'s claim (`metaCk π S`,
`metaTMR`'s row) and the apply thread's half at `c`, reads the number `c` (`ApplyLeasePrimary`'s `prev`). -/
theorem srvClaimKey_tie (hU : binary.bigEndian.Uint64.spec (GF := GF) (hG := hG)) :
    ∀ (r : GoInterfaceOk) (Tok : IProp GF) (P : backend.BParams) (S : backend.Data) (π : ApplyPhys) (c : w64),
    P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        □ claimRangeSpecV r Tok (backend.dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) ∗ Tok ∗
        metaCk π P S ∗ dghostVar π.ck (DFrac.own (1 : Qp).half) c }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadLeasePrimaryClaim))
        (Val #(GoInterface.ok r)))
    {{ (index member : w64) (ok : Bool), RET (PairV (PairV #index #member) #ok);
        ⌜index = c⌝ ∗ Tok ∗ metaCk π P S ∗ dghostVar π.ck (DFrac.own (1 : Qp).half) c }} := by
  intro r Tok P S π c hk
  wp_start_folded as ⟨#Hcr, HT, HL, Hc⟩
  iunfold metaCk at HL
  ihave %Heq := dghostVar_agree _ _ _ _ _ $$ HL Hc
  rw [claimOfP_hk hk] at Heq
  wp_apply (UnsafeReadLeasePrimaryClaim_val hU r Tok _) $$ [HT] as %index %member %ok ⟨%Hv, HT⟩
  · iframe HT; iframe #
  iapply HΦ
  iframe HT Hc
  isplitr
  · ipureintro; rw [Hv.1, Heq]
  iunfold metaCk; iexact HL

/-- **A loaded backend's claim key is its log's claim** (claim tie step 4, A3, ledger 2026-12-08: restated over a
reader tied to the stored bytes `v`; until then over any meta reader and the backend's log `A₀`, `sorry`):
`schema.ReadLeasePrimaryClaim`, through a reader whose claim reads return `v` (`claimReadTxV`), returns the record
whose claim (`claimOf`) is `v`'s number `c`. The caller ties `v` to the log (`dbImage`'s claim) and the reader to
the backend's data (`bk_claimReadTxV`). -/
theorem srvClaimLoad_tie (hU : binary.bigEndian.Uint64.spec (GF := GF) (hG := hG)) :
    ∀ (rt : GoInterfaceOk) (RT : IProp GF) (v : Option GoString) (c : w64), claimNum v = c →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        claimReadTxV rt RT v ∗ RT }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.ReadLeasePrimaryClaim))
        (Val #(GoInterface.ok rt)))
    {{ (index member : w64) (ok : Bool), RET (PairV (PairV #index #member) #ok);
        ⌜claimOf index ok = c⌝ ∗ RT }} := by
  intro rt RT v c hc
  wp_start as ⟨#Hrt, HRT⟩
  unfold claimReadTxV
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply Hrt $$ [$HRT] as ⟨%Tok, HTok, #Hcl, #HRUnlock⟩
  (try wp_auto)
  wp_apply (UnsafeReadLeasePrimaryClaim_val hU rt Tok v) $$ [$HTok] as %index %member %ok ⟨%Hv, HTok⟩
  · iframe #
  (try wp_auto)
  wp_apply HRUnlock $$ [$HTok] as HRT
  (try wp_auto)
  iapply HΦ; iframe HRT
  ipureintro; rw [Hv.2, hc]

end tie

end EtcdGrove
end Perennial
