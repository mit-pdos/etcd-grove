/-
The batch transaction below the buffers (`batch_tx.go`'s `batchTx` methods): the writer's
fields and bbolt's write transaction for a state `st` (`btW`), which `batchTx.UnsafePut` and
the others change before `batchTxBuffered`'s wrapper updates the write buffer (in between,
`sessWf` does not hold: bbolt's writer has the entry, the write buffer not yet). And what a
batch transaction's method reads of the backend (`isBackend_bt`). Lean-first (no Rocq
counterpart); see `InvBackend.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.TrackedLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.TrkModel
public import Spec.go_uber_org.zap.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

section preds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `int64` is not an interface type (Perennial has the instance for `go.Named _ _`, which
`go.int64` is, but instance search does not unfold it): what `MethodResolve` needs of
`time.Duration` (underlying `int64`) for `d.Seconds()`. -/
instance notInterface_int64 [GooseExts] : go.NotInterface go.int64 := ⟨by unfold go.int64; trivial⟩

/-- The batch transaction's writer for `st`: its `tx` and `pending` fields and bbolt's write
transaction `st.tx` (begun at `st.C`, contents `st.S`). The rest of `st` is not its. -/
def btW (γ : BNames) (t : Loc) (st : BSess) : IProp GF :=
  iprop(txFOf t ↦ st.tx ∗ pendOf t ↦ st.pend ∗ ownWTx st.tx st.nm st.C st.S)

/-- What a batch transaction's method reads of its backend: the backend field, the logger (not
nil), the batch limit, the hooks, the batch lock, bbolt's database. -/
theorem isBackend_bt (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      ∃ (db lg : Loc) (h : GoInterface) (Pkh Sv : IProp GF) (Hk : Data → IProp GF), beOf t ↦□ b ∗
        bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗
        bF go!"batchLimit" b ↦□ P.limit ∗ bF go!"hooks" b ↦□ h ∗ hooksSpecH γ P Pk Pkh Sv b t h Pr Hk ∗
        □ (Sv -∗ Pkh -∗ Pk) ∗
        sync.isMutex γ.mu (muOf t) (batchFree γ P W Pk b t Pr) ∗ bDB γ db ∗ ⌜P.Wf⌝ := by
  iintro ⟨#Hb, #Ht⟩
  unfold isBackend isBackendXH
  icases Hb with ⟨%t', %rt, %tm, %db, %lg, %h, %Pkh, %Sv, %HkC, #Ht', #-, #Hl, #Hlg, #Hlgn, #Hh, #Hbe, #-, #Hhs, #Hgb, #Hm, #-, #-, #-, #-, #-, #-, #Hdb, %HP, -⟩
  icombine Ht Ht' gives %Heq
  subst Heq
  iexists db, lg, h, Pkh, Sv, HkC
  iframe #
  ipureintro
  exact HP

/-- (2026-11-04, R2b-3c) **The backend's bbolt database and its file**: the `db` field's guard
(`Close` reads it under `b.mu`), the database, the ghost record of it and the file it is. -/
theorem isBackend_dbFile (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackend γ P W Pk b Pr ⊢
      ∃ (db : Loc) (path : GoString),
        sync.isRWMutexGuard (bF go!"mu" b) (bmGuard γ.db b) ∗
        bDB γ db ∗ bFile γ path ∗ dbFile db γ.db path := by
  iintro #Hb
  unfold isBackend isBackendXH
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, %Pkh, %Sv, %HkC, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hmu, #Hdb, -, ⟨%path, #Hd, #Hf, -⟩, -⟩
  iexists db, path
  iframe #

/-- What the backend's own methods read of it: the logger (not nil), the metrics, the batch
transaction and the read transaction. -/
theorem isBackend_b (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackend γ P W Pk b Pr ⊢
      ∃ (t rt db lg : Loc), bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗
        bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ metricsInv b ∗ beOf t ↦□ b ∗
        sync.isMutex γ.mu (muOf t) (batchFree γ P W Pk b t Pr) ∗
        sync.isRWMutexGuard (rmuOf (baseOf rt)) (rtRes γ P rt) ∗
        sync.isRWMutexGuard (bF go!"mu" b) (bmGuard γ.db b) ∗
        bDB γ db ∗ cacheInv γ ∗ ⌜P.Wf⌝ := by
  iintro #Hb
  unfold isBackend isBackendXH
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, %Pkh, %Sv, %HkC, #Ht, #Hrt, #Hl, #Hlg, #Hlgn, #Hh, #Hbe, #-, #Hhs, -, #Hm, #Hrm, #-, #-, #Hci, #Hmi, #Hmu, #Hdb, %HP, -⟩
  iexists t, rt, db, lg
  iframe #
  ipureintro
  exact HP

/-- `atomic.StoreInt64` on one of the backend's metrics fields. -/
theorem wp_metricStore (b : Loc) (f : GoString) (v : w64)
    (hf : f = go!"size" ∨ f = go!"sizeInUse" ∨ f = go!"commits" ∨ f = go!"openReadTxN") :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ metricsInv b }}
      (App (App (Val (@! _root_.Perennial.sync.atomic.StoreInt64)) (Val #(bF f b))) (Val #v))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hat, #Hm⟩ HΦ
  iapply (sync.atomic.wp_StoreInt64 (bF f b) v) $$ Hat
  unfold metricsInv
  iinv Hm with >Hi Hclose
  icases Hi with ⟨%a, %c, %d, %e, Ha, Hc, Hd, He⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  rcases hf with rfl | rfl | rfl | rfl
  · iexists a
    iframe Ha
    iintro Ha
    imod Hmask with -
    imod Hclose $$ [Ha Hc Hd He] with -
    · inext; iexists v, c, d, e; iframe
    imodintro
    iapply HΦ
    itrivial
  · iexists c
    iframe Hc
    iintro Hc
    imod Hmask with -
    imod Hclose $$ [Ha Hc Hd He] with -
    · inext; iexists a, v, d, e; iframe
    imodintro
    iapply HΦ
    itrivial
  · iexists d
    iframe Hd
    iintro Hd
    imod Hmask with -
    imod Hclose $$ [Ha Hc Hd He] with -
    · inext; iexists a, c, v, e; iframe
    imodintro
    iapply HΦ
    itrivial
  · iexists e
    iframe He
    iintro He
    imod Hmask with -
    imod Hclose $$ [Ha Hc Hd He] with -
    · inext; iexists a, c, d, v; iframe
    imodintro
    iapply HΦ
    itrivial

/-- `atomic.AddInt64(&b.commits, v)`. -/
theorem wp_commitsAdd (b : Loc) (v : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ metricsInv b }}
      (App (App (Val (@! _root_.Perennial.sync.atomic.AddInt64)) (Val #(bF go!"commits" b))) (Val #v))
    {{ (n : w64), RET #n; True }} := by
  iintro %Φ ⟨#Hat, #Hm⟩ HΦ
  iapply (sync.atomic.wp_AddInt64 (bF go!"commits" b) v) $$ Hat
  unfold metricsInv
  iinv Hm with >Hi Hclose
  icases Hi with ⟨%a, %c, %d, %e, Ha, Hc, Hd, He⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists d
  iframe Hd
  iintro Hd
  imod Hmask with -
  imod Hclose $$ [Ha Hc Hd He] with -
  · inext; iexists a, c, d + v, e; iframe
  imodintro
  iapply HΦ
  itrivial

/-- The batch lock's half of the flag, for a state that keeps what the flag and the bit say
(`fkOk`). -/
theorem fkHalfF_mono (γ : BNames) (P : BParams) {st st' : BSess}
    (hF : ∀ f g, fkOkG P f g st → fkOkG P f g st') (hV : fkVals st'.S = fkVals st.S)
    (hD : dlR P st'.dl = dlR P st.dl) :
    fkHalfF (GF := GF) γ P st ⊢ fkHalfF γ P st' := by
  unfold fkHalfF
  rw [hV, hD]
  iintro ⟨⟨%f, %w, Ha, #Hv, %Hf⟩, Hd⟩
  iframe Hd
  iexists f, w
  iframe Ha Hv
  ipureintro
  exact hF f w Hf

/-- A reader's lower bound of the flag, with the bit, for a state `rv` of which the batch lock's
state gives what they say (a write-back's or a commit's new readers' state). -/
theorem fkHalfF_rd (γ : BNames) (P : BParams) (st : BSess) (rv : RView)
    (h : ∀ f g, fkOkG P f g st → fkOkRvG P f g rv) :
    fkHalfF (GF := GF) γ P st ⊢ fkHalfF γ P st ∗ fkRdF γ P rv := by
  unfold fkHalfF fkRdF
  iintro ⟨⟨%f, %w, Ha, #Hv, %Hf⟩, Hd⟩
  ihave #Hlb := monoNatLbOwn_get γ.fk _ f $$ Ha
  isplitl
  · iframe Hd; iexists f, w; iframe Ha Hv; ipureintro; exact Hf
  · iexists f, w; iframe Hlb Hv; ipureintro; exact h f w Hf

theorem fk_halves (γ : BNames) (n : Nat) :
    monoNatAuthOwn (GF := GF) γ.fk 1 n ⊣⊢
      monoNatAuthOwn γ.fk (1 : Qp).half n ∗ monoNatAuthOwn γ.fk (1 : Qp).half n := by
  have h := (monoNatAuthOwn_fractional (GF := GF) γ.fk n).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

/-- The batch lock's half of the flag and the client's, raised by one (a put of a
compaction key, of a well-formed value: `hR`), and both halves of the compaction keys' values
updated to the new writer's contents' (2026-11-04). -/
theorem fkHalfF_raise (γ : BNames) (P : BParams) (st st' : BSess) (g : Nat)
    (hR : ∀ f g, fkOkG P f g st → fkOkG P (f + 1) g st') (hD : dlR P st'.dl = dlR P st.dl) :
    ⊢ fkHalfF (GF := GF) γ P st -∗ fkOwn γ g ==∗ fkHalfF γ P st' ∗ ∃ g' : Nat, fkOwn γ g' := by
  unfold fkHalfF fkOwn fkdOwn
  rw [hD]
  iintro ⟨⟨%f, %w, H1, #Hv, %Hf⟩, Hd1, Hx1⟩ ⟨H2, ⟨%v, Hd2⟩, Hx2⟩
  imod ghostVar_update_halves (fkVals st'.S) γ.fkd _ _ $$ Hd1 Hd2 with ⟨Hd1, Hd2⟩
  ihave %Hag := monoNatAuthOwn_agree γ.fk _ _ _ _ $$ H1 H2
  obtain ⟨-, rfl⟩ := Hag
  ihave H := (fk_halves γ f).2 $$ [H1 H2]
  · iframe
  imod mono_nat_own_update (f + 1) (Nat.le_succ f) $$ H with ⟨H, -⟩
  icases (fk_halves γ (f + 1)).1 $$ H with ⟨H1, H2⟩
  imodintro
  isplitl [H1 Hd1 Hx1]
  · iframe Hd1 Hx1
    iexists f + 1, w
    iframe H1 Hv
    ipureintro
    exact hR f w Hf
  · iexists f + 1
    iframe H2 Hx2
    iexists fkVals st'.S
    iexact Hd2

/-- What a put of key `k` in bucket `n` does to the flag: with the client's half if `k` is a
compaction key (both halves raised; the state keeps the bit, `hR`), else the state keeps what the
flag and the bit say (`hF`). -/
theorem fkHalfF_put (γ : BNames) (P : BParams) {st st' : BSess} (n k : GoString)
    (hF : ¬ fkKey n k → ∀ f g, fkOkG P f g st → fkOkG P f g st')
    (hR : fkKey n k → ∀ f g, fkOkG P f g st → fkOkG P (f + 1) g st')
    (hV : ¬ fkKey n k → fkVals st'.S = fkVals st.S) (hD : dlR P st'.dl = dlR P st.dl) :
    ⊢ fkHalfF (GF := GF) γ P st -∗ fkPut γ n k ==∗ fkHalfF γ P st' ∗ fkPut γ n k := by
  unfold fkPut
  by_cases hk : fkKey n k
  · rw [if_pos hk]
    iintro Hf ⟨%g, Ho⟩
    iapply fkHalfF_raise γ P st st' g (hR hk) hD $$ Hf Ho
  · rw [if_neg hk]
    iintro Hf -
    ihave Hf := fkHalfF_mono γ P (hF hk) (hV hk) hD $$ Hf
    imodintro
    iframe Hf


theorem ok_halves (γ : BNames) (n : Nat) :
    monoNatAuthOwn (GF := GF) γ.okf 1 n ⊣⊢
      monoNatAuthOwn γ.okf (1 : Qp).half n ∗ monoNatAuthOwn γ.okf (1 : Qp).half n := by
  have h := (monoNatAuthOwn_fractional (GF := GF) γ.okf n).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

/-- (G1(a), 2026-12-08) The batch lock's half of the open-value keys' flag, for a state that keeps
the open-value keys' values. -/
theorem okHalf_mono (γ : BNames) (P : BParams) {st st' : BSess}
    (hO : ∀ d, okValSt P d st → okValSt P d st') :
    okHalf (GF := GF) γ P st ⊢ okHalf γ P st' := by
  unfold okHalf
  iintro ⟨%f, %g, Ha, #Hv, %Hf⟩
  iexists f, g
  iframe Ha Hv
  ipureintro
  exact okOkG_mono hO f g Hf

/-- (G1(a)) A reader's lower bound of the open-value keys' flag, for a state `rv` of which the batch
lock's state gives what they say. -/
theorem okHalf_rd (γ : BNames) (P : BParams) (st : BSess) (rv : RView)
    (h : ∀ f g, okOkG P f g st → okOkRvG P f g rv) :
    okHalf (GF := GF) γ P st ⊢ okHalf γ P st ∗ okRd γ P rv := by
  unfold okHalf okRd
  iintro ⟨%f, %g, Ha, #Hv, %Hf⟩
  ihave #Hlb := monoNatLbOwn_get γ.okf _ f $$ Ha
  isplitl
  · iexists f, g; iframe Ha Hv; ipureintro; exact Hf
  · iexists f, g; iframe Hlb Hv; ipureintro; exact h f g Hf

/-- (G1(a)) A put of an open-value key: both halves of its flag raised by one. -/
theorem okHalf_raise (γ : BNames) (P : BParams) (st st' : BSess) (n : Nat) :
    ⊢ okHalf (GF := GF) γ P st -∗ okOwn γ n ==∗ okHalf γ P st' ∗ okOwn γ (n + 1) := by
  unfold okHalf okOwn
  iintro ⟨%f, %g, H1, #Hv, %Hf⟩ H2
  ihave %Hag := monoNatAuthOwn_agree γ.okf _ _ _ _ $$ H1 H2
  obtain ⟨-, rfl⟩ := Hag
  ihave H := (ok_halves γ f).2 $$ [H1 H2]
  · iframe
  imod mono_nat_own_update (f + 1) (Nat.le_succ f) $$ H with ⟨H, -⟩
  icases (ok_halves γ (f + 1)).1 $$ H with ⟨H1, H2⟩
  imodintro
  isplitl [H1]
  · iexists f + 1, g
    iframe H1 Hv
    ipureintro
    exact okOkG_raise f g Hf
  · iexact H2

/-- What a put of key `k` in bucket `n` does to the open-value keys' flag: with the client's half if
`k` is one (both halves raised), else the state keeps their values (`hO`). -/
theorem okHalf_put (γ : BNames) (P : BParams) {st st' : BSess} (n k : GoString)
    (hO : P.ok n k = false → ∀ d, okValSt P d st → okValSt P d st') :
    ⊢ okHalf (GF := GF) γ P st -∗ okPut γ P n k ==∗ okHalf γ P st' ∗ okPut γ P n k := by
  unfold okPut
  cases hk : P.ok n k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hf -
    ihave Hf := okHalf_mono γ P (hO hk) $$ Hf
    imodintro
    iframe Hf
  · simp only [↓reduceIte]
    iintro Hf ⟨%g, Ho⟩
    imod okHalf_raise γ P st st' g $$ Hf Ho with ⟨Hf, Ho⟩
    imodintro
    iframe Hf
    iexists g + 1
    iexact Ho

/-- The batch lock's halves of the flags, for a state that keeps what the flags say. -/
theorem fkHalf_mono (γ : BNames) (P : BParams) {st st' : BSess}
    (hF : ∀ f g, fkOkG P f g st → fkOkG P f g st') (hV : fkVals st'.S = fkVals st.S)
    (hD : dlR P st'.dl = dlR P st.dl) (hO : ∀ d, okValSt P d st → okValSt P d st') :
    fkHalf (GF := GF) γ P st ⊢ fkHalf γ P st' := by
  unfold fkHalf
  iintro ⟨H1, H2, H3⟩
  isplitl [H1]
  · iapply fkHalfF_mono γ P hF hV hD $$ H1
  isplitl [H2]
  · iapply okHalf_mono γ P hO $$ H2
  · iapply dpdHalf_mono γ P hD $$ H3

/-- A reader's lower bounds of the flags, for a state `rv` of which the batch lock's state gives what
they say (a write-back's or a commit's new readers' state). -/
theorem fkHalf_rd (γ : BNames) (P : BParams) (st : BSess) (rv : RView)
    (h : ∀ f g, fkOkG P f g st → fkOkRvG P f g rv) (hO : ∀ f g, okOkG P f g st → okOkRvG P f g rv)
    (hH : hkRdV P rv) :
    fkHalf (GF := GF) γ P st ⊢ fkHalf γ P st ∗ fkRd γ P rv := by
  unfold fkHalf fkRd
  iintro ⟨H1, H2, H3⟩
  icases fkHalfF_rd γ P st rv h $$ H1 with ⟨H1, #Hr1⟩
  icases okHalf_rd γ P st rv hO $$ H2 with ⟨H2, #Hr2⟩
  iframe H1 H2 H3 Hr1 Hr2
  ipureintro; exact hH

/-- (I-B, D67) A reader's state after a commit (the read buffer reset) sees the committed data on the hook keys. -/
theorem hkRdV_reset (P : BParams) (C : Data) (R : RBuf) : hkRdV P (C, R.reset) := by
  intro n k _ _; rw [vOf_resetC]

/-- (I-B, D67) A reader's state over an empty read buffer sees the committed data. -/
theorem hkRdV_empty (P : BParams) (C : Data) : hkRdV P (C, ⟨∅, W64 0⟩) := by
  intro n k _ _; rw [vOf_emptyR]

/-- `fkHalfF_put` with the open-value keys' flag (`okHalf_put`). -/
theorem fkHalf_put (γ : BNames) (P : BParams) {st st' : BSess} (n k : GoString)
    (hF : ¬ fkKey n k → ∀ f g, fkOkG P f g st → fkOkG P f g st')
    (hR : fkKey n k → ∀ f g, fkOkG P f g st → fkOkG P (f + 1) g st')
    (hV : ¬ fkKey n k → fkVals st'.S = fkVals st.S) (hD : dlR P st'.dl = dlR P st.dl)
    (hO : P.ok n k = false → ∀ d, okValSt P d st → okValSt P d st') :
    ⊢ fkHalf (GF := GF) γ P st -∗ fkPut γ n k -∗ okPut γ P n k ==∗
      fkHalf γ P st' ∗ fkPut γ n k ∗ okPut γ P n k := by
  unfold fkHalf
  iintro ⟨H1, H2, H3⟩ Hf Ho
  imod fkHalfF_put γ P n k hF hR hV hD $$ H1 Hf with ⟨H1, Hf⟩
  imod okHalf_put γ P n k hO $$ H2 Ho with ⟨H2, Ho⟩
  ihave H3 := dpdHalf_mono γ P hD $$ H3
  imodintro
  iframe H1 H2 H3 Hf Ho

/-- The readers' state of a commit (`commitSt st C'`), at the open-value keys. -/
theorem okRvOf_commit {P : BParams} {st : BSess} {C' : Data} {Rx : RBuf} (hC : C' = st.S ∨ C' = st.C) :
    ∀ f g, okOkG P f g st → okOkRvG P f g (C', Rx.reset) := fun f g h =>
  okOkRvG_of (st := commitSt st C' st.tx st.cnt Rx) (okOkG_mono (fun _ h => okValSt_commit hC h) f g h)

/-- The same with an empty read buffer (a snapshot's). -/
theorem okRvOf_commitE {P : BParams} {st : BSess} {C' : Data} (hC : C' = st.S ∨ C' = st.C) (v : w64) :
    ∀ f g, okOkG P f g st → okOkRvG P f g (C', ⟨∅, v⟩) := fun f g h =>
  okOkRvG_empty (R := st.R.reset) v (okRvOf_commit hC f g h)

/-- The readers' state of a write-back (`wbSt`), at the open-value keys. -/
theorem okRvOf_wb {P : BParams} {st : BSess} :
    ∀ f g, okOkG P f g st → okOkRvG P f g (st.C, writebackR st.W st.R) := fun f g h =>
  okOkRvG_of (st := wbSt P st) (okOkG_mono (fun _ h => okValSt_wb h) f g h)

/-- **The batch lock's quarter of the view, for a state with the readers' state unchanged that
keeps the deleted entries' agreement** (`hO`, given the physical view thin of the logical one). -/
theorem batchViewQ_mono (γ : BNames) (P : BParams) {st st' : BSess} (hC : st'.C = st.C)
    (hR : st'.R = st.R)
    (hO : ∀ L : VData, (∀ nk v, (vData P (st.C, st.R)).lookup nk = some v → L.lookup nk = some v) →
      dlsW P st L → dlsW P st' L) :
    batchViewQ (GF := GF) γ P st ⊢ batchViewQ γ P st' := by
  unfold batchViewQ viewQ
  rw [hC, hR]
  iintro ⟨%L, ⟨Hq, #Ht⟩, %Hd⟩
  ihave %Hsub := thinV_sub γ _ _ $$ Ht
  iexists L
  iframe Hq Ht
  ipureintro; exact hO L Hsub Hd

/-- A session's operation (one more pending operation, at most one more entry per bucket of the
write buffer, the committed data, the read buffer and the counters unchanged) keeps the batch
lock's ghost share; one that leaves the hook's own keys and the tracked buckets, without the
client's halves of them. -/
theorem batchGhost_step (γ : BNames) (P : BParams) {st st' : BSess} (hC : st'.C = st.C)
    (hR : st'.R = st.R) (hc : st'.cnt = st.cnt) (hp : sint.nat st'.pend = sint.nat st.pend + 1)
    (hW : ∀ i, (bkOf st'.W.bks i).length ≤ (bkOf st.W.bks i).length + 1)
    (hS : hkData P st'.S = hkData P st.S) (hB : rbData P st'.S = rbData P st.S)
    (hF : ∀ f g, fkOkG P f g st → fkOkG P f g st') (hV : fkVals st'.S = fkVals st.S)
    (hD : dlR P st'.dl = dlR P st.dl)
    (hT : trkOk P st st.tk → trkOk P st' st'.tk)
    (hO : ∀ L : VData, (∀ nk v, (vData P (st.C, st.R)).lookup nk = some v → L.lookup nk = some v) →
      dlsW P st L → dlsW P st' L)
    (hK : ∀ m, P.RB m = true → st'.tk m = st.tk m) (hcw : st'.cw = st.cw) (c : Bool := false)
    (hOk : ∀ d, okValSt P d st → okValSt P d st' := by okv_tac)
    (hN : st'.nm = st.nm := by first | rfl | simp_all) :
    ⊢ bufRc (GF := GF) st' -∗ batchGhost γ P st c -∗ batchGhost γ P st' c := by
  unfold batchGhost batchGhostAt trkSide
  iintro #Hbr' ⟨Hv, Hrest⟩
  ihave Hv := batchViewQ_mono γ P hC hR hO $$ Hv
  iframe Hv
  icases Hrest with ⟨%n, %w, %u, Hr, Ha, Hm, Hu, Ho, ⟨Hk, Hrr⟩, Hfk, -, %Hok⟩
  ihave Hrr := rbrSide_congr γ P st st' hC hR c
    (fun h h1 h2 => by rw [hcw]; exact h h1 (by rw [← hc]; exact h2)) $$ Hrr
  rw [hC, hR, hN, trkHalf_eq γ P (S := st.S) (S' := st'.S) hS hB (tkI P st),
    ← tkI_congr (fun m hm => ⟨hK m hm, by rw [hcw]⟩)]
  iexists n, w, u
  iframe
  isplitl
  · iapply fkHalf_mono γ P hF hV hD hOk $$ Hfk
  iframe #
  ipureintro
  exact bgOk_step Hok hR hc hp hW hT

/-- Contents that differ only at `n` have tracked buckets that differ only at `n`. -/
theorem rbData_other (P : BParams) {S S' : Data} {n : GoString}
    (h : ∀ m, m ≠ n → S'.lookup m = S.lookup m) :
    ∀ m, m ≠ n → (rbData P S').lookup m = (rbData P S).lookup m := by
  intro m hm
  rw [rbData_lookup, rbData_lookup, h m hm]

/-- A put changes the writer's contents at its bucket only. -/
theorem BSess.put_S_other (st : BSess) (bi : BucketInfo) (k v : GoString) (seq : Bool) :
    ∀ m, m ≠ bi.name → (st.put bi k v seq).S.lookup m = st.S.lookup m := by
  intro m hm
  show (st.S.insert bi.name _).lookup m = _
  exact GMap.lookup_insert_ne _ _ (Ne.symm hm)

/-- A delete changes the writer's contents at its bucket only. -/
theorem BSess.del_S_other (st : BSess) (bi : BucketInfo) (k : GoString) :
    ∀ m, m ≠ bi.name → (st.del bi k).S.lookup m = st.S.lookup m := by
  intro m hm
  show (st.S.insert bi.name _).lookup m = _
  exact GMap.lookup_insert_ne _ _ (Ne.symm hm)

/-- A bucket's creation changes the writer's contents at it only. -/
theorem BSess.create_S_other (st : BSess) (bi : BucketInfo) :
    ∀ m, m ≠ bi.name → (st.create bi).S.lookup m = st.S.lookup m := by
  intro m hm
  show (if st.S.lookup bi.name = none then st.S.insert bi.name ∅ else st.S).lookup m = _
  split
  · exact GMap.lookup_insert_ne _ _ (Ne.symm hm)
  · rfl

/-- A bucket's deletion changes the writer's contents at it only. -/
theorem BSess.delBucket_S_other (st : BSess) (bi : BucketInfo) :
    ∀ m, m ≠ bi.name → (st.delBucket bi).S.lookup m = st.S.lookup m := by
  intro m hm
  show (st.S.delete bi.name).lookup m = _
  exact GMap.lookup_delete_ne _ (Ne.symm hm)

/-- A session's operation on the bucket `n` (as `batchGhost_step`, the hook's own keys
unchanged): with the client's half of the tracked buckets if `n` is one (`rbPut`), both halves
updated to the new contents; else they are unchanged. -/
theorem batchGhost_step_rb (γ : BNames) (P : BParams) {st st' : BSess} (hC : st'.C = st.C)
    (hR : st'.R = st.R) (hc : st'.cnt = st.cnt) (hp : sint.nat st'.pend = sint.nat st.pend + 1)
    (hW : ∀ i, (bkOf st'.W.bks i).length ≤ (bkOf st.W.bks i).length + 1) (n : GoString)
    (hS : hkData P st'.S = hkData P st.S)
    (hB : P.RB n = false → rbData P st'.S = rbData P st.S)
    (hF : ∀ f g, fkOkG P f g st → fkOkG P f g st') (hV : fkVals st'.S = fkVals st.S)
    (hBT : P.RB n = true → ∃ i, P.BT.lookup n = some i)
    (hO : ∀ m, m ≠ n → st'.S.lookup m = st.S.lookup m)
    (hD : dlR P st'.dl = dlR P st.dl)
    (hT : trkOk P st st.tk → trkOk P st' st'.tk)
    (hDl : ∀ L : VData, (∀ nk v, (vData P (st.C, st.R)).lookup nk = some v → L.lookup nk = some v) →
      dlsW P st L → dlsW P st' L)
    (hK : ∀ m, m ≠ n → st'.tk m = st.tk m)
    (k c : Bool) (hOc : ∀ m, m ≠ n → st'.cw m = st.cw m) (hcw : k = false → st'.cw n = st.cw n)
    (hcwT : k = true → st.tk n = .idle ∨ st.cw n = true → st'.tk n = .idle ∨ st'.cw n = true)
    (hkc : k = true → c = true) (hOk : ∀ d, okValSt P d st → okValSt P d st' := by okv_tac)
    (secured : Bool := false)
    (hN : st'.nm = st.nm := by first | rfl | simp_all) :
    ⊢ bufRc (GF := GF) st' -∗ batchGhost γ P st c -∗ rbPutCell secured γ P n st.S k ={⊤}=∗
      batchGhost γ P st' c ∗ rbPutCell secured γ P n st'.S k := by
  unfold batchGhost batchGhostAt trkSide trkHalf
  iintro #Hbr' ⟨Hv, Hrest⟩ Hc
  ihave Hv := batchViewQ_mono γ P hC hR hDl $$ Hv
  icases Hrest with ⟨%n0, %w, %u, Hr, Ha, Hm, Hu, Ho, ⟨⟨Hk, Hb⟩, Hrr⟩, Hfk, -, %Hok⟩
  imod rbWriteCell secured γ P st st' n k c hC hR (by rw [hc]) hBT hB
    (fun m hm => ⟨hK m hm, hO m hm, hOc m hm⟩) hcw hcwT hkc $$ [$Hb $Hc $Hrr] with ⟨Hb, Hc, Hrr⟩
  rw [hC, hR, hN, hS]
  ihave Hfk := fkHalf_mono γ P hF hV hD hOk $$ Hfk
  imodintro
  isplitl [Hv Hr Ha Hm Hu Ho Hk Hb Hrr Hfk]
  · iframe Hv
    iexists n0, w, u
    iframe
    iframe #
    ipureintro
    exact bgOk_step Hok hR hc hp hW hT
  · iexact Hc

/-- **The batch lock's half of the flag and the safe-range deleted entries, with the client's
half of the latter** (the user's decision, 2026-11-04, probe M2): a delete from a safe-range bucket
updates both halves of the deleted entries to the new state's; the flag and the compaction keys'
values as `fkHalf_mono`. -/
theorem fkHalfF_dl (γ : BNames) (P : BParams) {st st' : BSess}
    (hF : ∀ f g, fkOkG P f g st → fkOkG P f g st') (hV : fkVals st'.S = fkVals st.S) :
    ⊢ fkHalfF (GF := GF) γ P st -∗ (∃ f : Nat, fkOwn γ f) ==∗
      fkHalfF γ P st' ∗ ∃ f : Nat, fkOwn γ f := by
  unfold fkHalfF fkOwn dlsOwn
  rw [hV]
  iintro ⟨⟨%f, %w, Ha, #Hv, %Hf⟩, Hd, Hx1⟩ ⟨%g, H2, Hd2, %X, Hx2⟩
  imod ghostVar_update_halves (dlR P st'.dl) γ.dls _ _ $$ Hx1 Hx2 with ⟨Hx1, Hx2⟩
  imodintro
  isplitl [Ha Hd Hx1]
  · iframe Hd Hx1
    iexists f, w
    iframe Ha Hv
    ipureintro; exact hF f w Hf
  · iexists g
    iframe H2 Hd2
    iexists dlR P st'.dl
    iexact Hx2

/-- (#92 landing 2a, ledger 2026-12-18) **A safe-range delete sets the batch lock's delete variable to `none`**: the
other half is the commit invariant's, opened here, where the delete right's share proves the mark unset (`dmarkOk_del`,
or the stopped halves, `dmarkStop_del`). (#92 landing 2b-3 stage 2) In both modes: in crash mode the commit invariant is
the crash-aware one, opened with the crash token (its swapping case holds the mark as the live case does). -/
theorem dpdHalf_del (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) (q : Qp) {st st' : BSess} :
    ⊢ isBackend (hlc := hlc) (GF := GF) γ P W Pk b Pr -∗ srdRight γ b q -∗ dpdHalf γ P st -∗
      |NC={⊤}=> (srdRight γ b q ∗ dpdHalf γ P st') := by
  iintro #Hb Hs Hd
  unfold dpdHalf
  icases Hd with ⟨%o, Hd1, -⟩
  ihave Hpost : ghostVar γ.dpd (1 : Qp).half (none : Option (GMap (GoString × GoString) GoString)) -∗
      (∃ o : Option (GMap (GoString × GoString) GoString), ghostVar γ.dpd (1 : Qp).half o ∗
        ⌜∀ X, o = some X → dlR P st'.dl = X⌝) $$ []
  · iintro H
    iexists none
    iframe H
    ipureintro; intro X h; cases h
  icases isBackend_cmtInvE γ P W Pk b Pr $$ Hb with ⟨⟨%Pkh, %Hk, %md, #Hc, #Ht⟩, -⟩
  cases md with
  | plain =>
    iapply ncfupd_of_fupd
    icases cmtInvMH_plain γ P W Pk Pkh Pr Hk $$ Hc with ⟨#Hc, -⟩
    iunfold cmtInv at Hc
    iinv Hc with Hbody Hclose
    iunfold cmtBody at Hbody
    icases Hbody with (⟨%Dc, %dbm, Hh, Hfk0, Hregs, >Hdm⟩ | ⟨>#Hst, >Hds⟩)
    · imod dmarkOk_del γ P Dc b q o $$ Hdm Hs Hd1 with ⟨Hdm, Hs, Hd1⟩
      imod Hclose $$ [Hh Hfk0 Hregs Hdm] with -
      · inext
        iunfold cmtBody
        ileft
        iexists Dc, dbm
        iframe Hh Hfk0 Hregs Hdm
      imodintro
      iframe Hs
      iapply Hpost $$ Hd1
    · imod dmarkStop_del γ o $$ Hds Hd1 with ⟨Hds, Hd1⟩
      imod Hclose $$ [Hds] with -
      · inext
        iunfold cmtBody
        iright
        iframe Hst Hds
      imodintro
      iframe Hs
      iapply Hpost $$ Hd1
  | crash i0 KB IC Out gic gout γt gq hh hK =>
    iunfold cmtInvMH at Hc
    iunfold cmtInvKcH at Hc
    icases Hc with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
    iintro Hnc
    iinv Hinv with Hbody Hclose
    imod notCrashed_or_crashed $$ [$Hnc $Hbody] with ⟨Hnc, Hbody⟩
    iunfold cmtBodyLast at Hbody
    icases Hbody with (⟨%Dc, %Dl, %i, Hq, Hk, HK, Hlast, Hfk0, Hregs, Hct, >Hdm⟩ | Hsw | ⟨Hst, Hds, Hrest⟩)
    · imod dmarkOk_del γ P Dc b q o $$ Hdm Hs Hd1 with ⟨Hdm, Hs, Hd1⟩
      imod Hclose $$ [Hq Hk HK Hlast Hfk0 Hregs Hct Hdm] with -
      · inext
        ileft
        iunfold cmtBodyLast
        ileft
        iexists Dc, Dl, i
        iframe Hq Hk HK Hlast Hfk0 Hregs Hct Hdm
      imodintro
      iframe Hnc Hs
      iapply Hpost $$ Hd1
    · iunfold cmtSwapL at Hsw
      icases Hsw with ⟨Hg, Hr, %Dc, %Dl, %i, %gd, Hi, Hrec, HK, Hlast, Hfk0, Hregs, >Hdm⟩
      imod dmarkOk_del γ P Dc b q o $$ Hdm Hs Hd1 with ⟨Hdm, Hs, Hd1⟩
      imod Hclose $$ [Hg Hr Hi Hrec HK Hlast Hfk0 Hregs Hdm] with -
      · inext
        ileft
        iunfold cmtBodyLast
        iright; ileft
        iunfold cmtSwapL
        iframe Hg Hr
        iexists Dc, Dl, i, gd
        iframe Hi Hrec HK Hlast Hfk0 Hregs Hdm
      imodintro
      iframe Hnc Hs
      iapply Hpost $$ Hd1
    · icases Hds with (>Hds | >#Hcr)
      rotate_left
      · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
      imod dmarkStop_del γ o $$ Hds Hd1 with ⟨Hds, Hd1⟩
      imod Hclose $$ [Hst Hds Hrest] with -
      · inext
        ileft
        iunfold cmtBodyLast
        iright; iright
        iframe Hst Hrest
        ileft; iexact Hds
      imodintro
      iframe Hnc Hs
      iapply Hpost $$ Hd1

/-- `fkHalfF_dl` with the open-value keys' flag kept (`okHalf_mono`), and (#92 landing 2a) the delete variable set to
`none` (`dpdHalf_del`: with the backend and the delete right's share). -/
theorem fkHalf_dl (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) (q : Qp) {st st' : BSess}
    (hF : ∀ f g, fkOkG P f g st → fkOkG P f g st') (hV : fkVals st'.S = fkVals st.S)
    (hO : ∀ d, okValSt P d st → okValSt P d st') :
    ⊢ isBackend (hlc := hlc) (GF := GF) γ P W Pk b Pr -∗ srdRight γ b q -∗
      fkHalf γ P st -∗ (∃ f : Nat, fkOwn γ f) -∗
      |NC={⊤}=> (srdRight γ b q ∗ fkHalf γ P st' ∗ ∃ f : Nat, fkOwn γ f) := by
  unfold fkHalf
  iintro #Hb Hs ⟨H1, H2, H3⟩ Ho Hnc
  imod fkHalfF_dl γ P hF hV $$ H1 Ho with ⟨H1, Ho⟩
  ihave H2 := okHalf_mono γ P hO $$ H2
  imod dpdHalf_del γ P W Pk b Pr q (st' := st') $$ Hb Hs H3 Hnc with ⟨Hnc, Hs, H3⟩
  imodintro
  iframe Hnc H1 H2 H3 Ho Hs

/-- **A delete from bucket `n`** (as `batchGhost_step_rb`), with the client's half of the deleted
entries if `n` is a safe-range bucket (`dlPut`), both halves updated; else they are unchanged. -/
theorem batchGhost_step_dl (γ : BNames) (P : BParams) {st st' : BSess} (hC : st'.C = st.C)
    (hR : st'.R = st.R) (hc : st'.cnt = st.cnt) (hp : sint.nat st'.pend = sint.nat st.pend + 1)
    (hW : ∀ i, (bkOf st'.W.bks i).length ≤ (bkOf st.W.bks i).length + 1) (n : GoString)
    (hS : hkData P st'.S = hkData P st.S)
    (hB : P.RB n = false → rbData P st'.S = rbData P st.S)
    (hF : ∀ f g, fkOkG P f g st → fkOkG P f g st') (hV : fkVals st'.S = fkVals st.S)
    (hBT : P.RB n = true → ∃ i, P.BT.lookup n = some i)
    (hO : ∀ m, m ≠ n → st'.S.lookup m = st.S.lookup m)
    (hD : P.SB n = false → dlR P st'.dl = dlR P st.dl)
    (hT : trkOk P st st.tk → trkOk P st' st'.tk)
    (hDl : ∀ L : VData, (∀ nk v, (vData P (st.C, st.R)).lookup nk = some v → L.lookup nk = some v) →
      dlsW P st L → dlsW P st' L)
    (hK : ∀ m, m ≠ n → st'.tk m = st.tk m)
    (k c : Bool) (hOc : ∀ m, m ≠ n → st'.cw m = st.cw m) (hcw : k = false → st'.cw n = st.cw n)
    (hcwT : k = true → st.tk n = .idle ∨ st.cw n = true → st'.tk n = .idle ∨ st'.cw n = true)
    (hkc : k = true → c = true) (hOk : ∀ d, okValSt P d st → okValSt P d st' := by okv_tac)
    (secured : Bool := false)
    (hN : st'.nm = st.nm := by first | rfl | simp_all) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) (q : Qp) :
    ⊢ isBackend (hlc := hlc) (GF := GF) γ P W Pk b Pr -∗ srdPut γ P b n q -∗
      bufRc st' -∗ batchGhost γ P st c -∗ rbPutCell secured γ P n st.S k -∗ dlPut γ P n -∗
      |NC={⊤}=> (batchGhost γ P st' c ∗ rbPutCell secured γ P n st'.S k ∗ dlPut γ P n ∗ srdPut γ P b n q) := by
  cases hsb : P.SB n
  · unfold dlPut srdPut
    rw [hsb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro #- Hsr #Hbr' Hg Hr -
    iapply ncfupd_of_fupd
    imod batchGhost_step_rb γ P hC hR hc hp hW n hS hB hF hV hBT hO (hD hsb) hT hDl hK k c hOc hcw hcwT hkc
      hOk secured $$ Hbr' Hg Hr
      with ⟨Hg, Hr⟩
    imodintro
    iframe Hg Hr Hsr
  · unfold dlPut srdPut
    rw [hsb]
    simp only [↓reduceIte]
    unfold batchGhost batchGhostAt
    iintro #Hb Hsr #Hbr' ⟨Hv, %n0, %w, %u, Hr0, Ha, Hm, Hu, Ho, Hk, Hfk, -, %Hok⟩ Hrp Hdp Hnc
    ihave Hv := batchViewQ_mono γ P hC hR hDl $$ Hv
    imod fkHalf_dl γ P W Pk b Pr q (st := st) (st' := st') hF hV hOk $$ Hb Hsr Hfk Hdp Hnc with ⟨Hnc, Hsr, Hfk, Hdp⟩
    iframe Hnc Hdp Hv Hsr
    unfold trkSide trkHalf
    icases Hk with ⟨⟨Hk, Hb⟩, Hrr⟩
    imod rbWriteCell secured γ P st st' n k c hC hR (by rw [hc]) hBT hB
      (fun m hm => ⟨hK m hm, hO m hm, hOc m hm⟩) hcw hcwT hkc $$ [$Hb $Hrp $Hrr] with ⟨Hb, Hrp, Hrr⟩
    rw [hC, hR, hN, hS]
    imodintro
    iframe Hrp
    iexists n0, w, u
    iframe
    iframe #
    ipureintro
    exact bgOk_step Hok hR hc hp hW hT

/-- A put of key `k` in bucket `n` (as `batchGhost_step`): with the client's half of the hook's
own keys if `k` is one (`hkPut`), and of the tracked buckets if `n` is one (`rbPut`), both halves
updated to the new contents; else they are unchanged. -/
theorem batchGhost_step_put (γ : BNames) (P : BParams) {st st' : BSess} (hC : st'.C = st.C)
    (hR : st'.R = st.R) (hc : st'.cnt = st.cnt) (hp : sint.nat st'.pend = sint.nat st.pend + 1)
    (hW : ∀ i, (bkOf st'.W.bks i).length ≤ (bkOf st.W.bks i).length + 1) (n k : GoString)
    (hS : P.hk n k = false → hkData P st'.S = hkData P st.S)
    (hB : P.RB n = false → rbData P st'.S = rbData P st.S)
    (hF : ¬ fkKey n k → ∀ f g, fkOkG P f g st → fkOkG P f g st')
    (hFk : fkKey n k → ∀ f g, fkOkG P f g st → fkOkG P (f + 1) g st')
    (hV : ¬ fkKey n k → fkVals st'.S = fkVals st.S)
    (hBT : P.RB n = true → ∃ i, P.BT.lookup n = some i)
    (hO : ∀ m, m ≠ n → st'.S.lookup m = st.S.lookup m)
    (hD : dlR P st'.dl = dlR P st.dl)
    (hT : trkOk P st st.tk → trkOk P st' st'.tk)
    (hDl : ∀ L : VData, (∀ nk v, (vData P (st.C, st.R)).lookup nk = some v → L.lookup nk = some v) →
      dlsW P st L → dlsW P st' L)
    (hK : ∀ m, m ≠ n → st'.tk m = st.tk m)
    (kc c : Bool) (hOc : ∀ m, m ≠ n → st'.cw m = st.cw m) (hcw : kc = false → st'.cw n = st.cw n)
    (hcwT : kc = true → st.tk n = .idle ∨ st.cw n = true → st'.tk n = .idle ∨ st'.cw n = true)
    (hkc : kc = true → c = true)
    (hOk : P.ok n k = false → ∀ d, okValSt P d st → okValSt P d st' := by okv_tac)
    (secured : Bool := false)
    (hN : st'.nm = st.nm := by first | rfl | simp_all) :
    ⊢ bufRc (GF := GF) st' -∗ batchGhost γ P st c -∗ hkPut γ P n k st.S -∗ rbPutCell secured γ P n st.S kc -∗
      fkPut γ n k ={⊤}=∗
      batchGhost γ P st' c ∗ hkPut γ P n k st'.S ∗ rbPutCell secured γ P n st'.S kc ∗ fkPut γ n k := by
  unfold batchGhost batchGhostAt trkSide trkHalf
  iintro #Hbr' ⟨Hv, Hrest⟩ Hhp Hrp Hfp
  ihave Hv := batchViewQ_mono γ P hC hR hDl $$ Hv
  icases Hrest with ⟨%n0, %w, %u, Hr, Ha, Hm, Hu, Ho, ⟨⟨Hk, Hb⟩, Hrr⟩, Hfk, -, %Hok⟩
  imod rbWriteCell secured γ P st st' n kc c hC hR (by rw [hc]) hBT hB
    (fun m hm => ⟨hK m hm, hO m hm, hOc m hm⟩) hcw hcwT hkc $$ [$Hb $Hrp $Hrr] with ⟨Hb, Hrp, Hrr⟩
  rw [hC, hR, hN]
  icases (hkPut_split γ P n k st.S).1 $$ Hhp with ⟨Hhp, Hop⟩
  imod fkHalf_put γ P (st := st) (st' := st') n k hF hFk hV hD hOk $$ Hfk Hfp Hop with ⟨Hfk, Hfp, Hop⟩
  ihave Hk2 : iprop(|==> (ghostVar γ.hkd (1 : Qp).half (hkData P st'.S) ∗ hkPutH γ P n k st'.S))
    $$ [Hk Hhp]
  · unfold hkPutH
    cases hk : P.hk n k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hS hk]
      imodintro
      iframe Hk
    · simp only [↓reduceIte]
      unfold hkOwn
      iapply ghostVar_update_halves (hkData P st'.S) γ.hkd _ _ $$ Hk Hhp
  imod Hk2 with ⟨Hk, Hhp⟩
  ihave Hhp := (hkPut_split γ P n k st'.S).2 $$ [$Hhp $Hop]
  imodintro
  iframe Hhp Hrp Hfp Hv
  iexists n0, w, u
  iframe
  iframe #
  ipureintro
  exact bgOk_step Hok hR hc hp hW hT

/-- The client's half of the hook's own keys agrees with the batch lock's state. -/
theorem batchLocked_hk (γ : BNames) (P : BParams) (b : Loc) (st : BSess)
    (d : GMap (GoString × GoString) GoString) :
    batchLocked (GF := GF) γ P b st ∗ hkOwn γ d ⊢
      batchLocked γ P b st ∗ hkOwn γ d ∗ ⌜d = hkData P st.S⌝ := by
  unfold batchLocked batchLockedAt batchGhost batchGhostAt hkOwn trkSide trkHalf
  iintro ⟨⟨%t, %db, #Ht, Hown, Hph, ⟨Hv, %n0, %w, %u, Hr, Ha, Hm, Hu, Ho, ⟨⟨Hk, Hb⟩, Hrr⟩, Hfk, #Hbr, %Hok⟩,
    %Hwf⟩,
    Hc⟩
  icombine Hc Hk gives %Heq
  iframe Hc
  isplitl
  · iexists t, db
    iframe
    iframe #
    ipureintro; exact ⟨Hok, Hwf⟩
  · ipureintro; exact Heq.2

/-- **The client's half of the compaction keys' values agrees with the batch lock's state**
(2026-11-04, round 16's F1: the client's half is inside `fkOwn`). -/
theorem batchLocked_fkd (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (v : FkVals) :
    batchLocked (GF := GF) γ P b st ∗ fkdOwn γ v ⊢
      batchLocked γ P b st ∗ fkdOwn γ v ∗ ⌜v = fkVals st.S⌝ := by
  unfold batchLocked batchLockedAt batchGhost batchGhostAt fkHalf fkHalfF fkdOwn
  iintro ⟨⟨%t, %db, #Ht, Hown, Hph, ⟨Hv, %n0, %w, %u, Hr, Ha, Hm, Hu, Ho, Hk, ⟨⟨Hfk, Hd, Hx⟩, Hokh⟩, #Hbr, %Hok⟩,
    %Hwf⟩, Hc⟩
  icombine Hc Hd gives %Heq
  iframe Hc
  isplitl
  · iexists t, db
    iframe
    iframe #
    ipureintro; exact ⟨Hok, Hwf⟩
  · ipureintro; exact Heq.2

/-- **The writer's contents are well formed at the value-checked keys** (#102 item 11, 2026-12-22), with the bit
`hvV` at `true`: what a commit publishes, and an image certificate is made of. -/
theorem batchLocked_hvWf (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (c : Bool := false) :
    hvV (GF := GF) γ true ∗ batchLocked γ P b st c ⊢ batchLocked γ P b st c ∗ ⌜hvWfD P st.S⌝ := by
  unfold batchLocked batchLockedAt batchGhost batchGhostAt fkHalf fkHalfF hvV fkVR
  iintro ⟨⟨%w0, %n1, %v1, #Hbit⟩, ⟨%t, %db, #Ht, Hown, Hph, ⟨Hv, %n0, %w, %u, Hr, Ha, Hm, Hu, Ho, Hk,
    ⟨⟨⟨%f, %g, Hf, #Hg, %Hfk⟩, Hd, Hx⟩, Hokh⟩, #Hbr, %Hok⟩, %Hwf⟩⟩
  ihave %Hag := dghostVar_agree γ.fkv (((w0, true), n1, v1) : FkG) DFrac.discard g DFrac.discard $$ Hbit Hg
  subst Hag
  isplitl
  · iexists t, db
    iframe
    iframe #
    ipureintro; exact ⟨⟨Hfk, Hok⟩, Hwf⟩
  · ipureintro; exact (Hfk.1.2.2 rfl).2.1

/-- **The deleted safe-range entries are a client's view's** (the user's decision, 2026-11-04,
probe M2), out of the hook's window: a session's put above every key of the view is not of one. -/
theorem batchLocked_dl (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (q : Qp) (vd : VData) :
    batchLocked (GF := GF) γ P b st ∗ bView γ q vd ⊢
      batchLocked γ P b st ∗ bView γ q vd ∗
        ⌜st.cnt.hw = false → ∀ nk, P.SB nk.1 = true → P.HB nk.1 = false → st.dl.lookup nk ≠ none →
          vd.lookup nk ≠ none⌝ := by
  unfold batchLocked batchLockedAt batchGhost batchGhostAt
  iintro ⟨⟨%t, %db, #Ht, Hown, Hph, ⟨Hv, Hrest⟩, %Hwf⟩, Hc⟩
  ihave ⟨Hv, Hc, %Hd⟩ := batchViewQ_dl γ P st q vd $$ [$Hv $Hc]
  iframe Hc
  isplitl
  · iexists t, db
    iframe
    iframe #
    ipureintro; exact Hwf
  · ipureintro; exact Hd

/-- The client's half of the tracked buckets agrees with the batch lock's state (leases T3: `lessor.Revoke`'s
delete from the `Lease` bucket, `BackendBridge.lean`). -/
theorem batchLocked_rb (γ : BNames) (P : BParams) (b : Loc) (st : BSess)
    (r : GMap GoString BktData) :
    batchLocked (GF := GF) γ P b st ∗ rbOwn γ r ⊢
      batchLocked γ P b st ∗ rbOwn γ r ∗ ⌜r = rbData P st.S⌝ := by
  unfold batchLocked batchLockedAt batchGhost batchGhostAt trkSide trkHalf rbOwn
  iintro ⟨⟨%t, %db, #Ht, Hown, Hph, ⟨Hv, %n0, %w, %u, Hr, Ha, Hm, Hu, Ho, ⟨⟨Hk, Hb⟩, Hrr⟩, Hfk, #Hbr, %Hok⟩,
    %Hwf⟩,
    Hc⟩
  icases rbSide_agree γ P (rbData P st.S) (fun _ => True) r $$ [$Hb $Hc] with ⟨Hb, Hc, %Heq⟩
  iframe Hc
  isplitl
  · iexists t, db
    iframe
    iframe #
    ipureintro; exact ⟨Hok, Hwf⟩
  · ipureintro; exact GMap.ext fun n => (Heq n trivial).symm

/-- **The client's part of the tracked buckets of `S` agrees with the batch lock's state** there
(decision 3; `batchLocked_rb` is the whole form). -/
theorem batchLocked_rbPart (γ : BNames) (P : BParams) (b : Loc) (st : BSess)
    (S : GoString → Prop) (r : GMap GoString BktData) :
    batchLocked (GF := GF) γ P b st ∗ rbPart γ S r ⊢
      batchLocked γ P b st ∗ rbPart γ S r ∗ ⌜∀ n, S n → (rbData P st.S).lookup n = r.lookup n⌝ := by
  unfold batchLocked batchLockedAt batchGhost batchGhostAt trkSide trkHalf
  iintro ⟨⟨%t, %db, #Ht, Hown, Hph, ⟨Hv, %n0, %w, %u, Hr, Ha, Hm, Hu, Ho, ⟨⟨Hk, Hb⟩, Hrr⟩, Hfk, #Hbr, %Hok⟩,
    %Hwf⟩,
    Hc⟩
  icases rbSide_agree γ P (rbData P st.S) S r $$ [$Hb $Hc] with ⟨Hb, Hc, %Heq⟩
  iframe Hc
  isplitl
  · iexists t, db
    iframe
    iframe #
    ipureintro; exact ⟨Hok, Hwf⟩
  · ipureintro; exact Heq

/-- **The idle part agrees with the batch lock's state, and stays idle** (observing the lock's
contents need not spend idleness). -/
theorem batchLocked_rbOwnIn (γ : BNames) (P : BParams) (b : Loc) (st : BSess)
    (S : GoString → Prop) (r : GMap GoString BktData) :
    batchLocked (GF := GF) γ P b st ∗ rbOwnIn γ S r ⊢
      batchLocked γ P b st ∗ rbOwnIn γ S r ∗ ⌜∀ n, S n → (rbData P st.S).lookup n = r.lookup n⌝ := by
  unfold batchLocked batchLockedAt batchGhost batchGhostAt trkSide trkHalf
  iintro ⟨⟨%t, %db, #Ht, Hown, Hph, ⟨Hv, %n0, %w, %u, Hr, Ha, Hm, Hu, Ho, ⟨⟨Hk, Hb⟩, Hrr⟩, Hfk, #Hbr, %Hok⟩,
    %Hwf⟩,
    Hc⟩
  icases rbSide_agree_in γ P (rbData P st.S) S r $$ [$Hb $Hc] with ⟨Hb, Hc, %Heq⟩
  iframe Hc
  isplitl
  · iexists t, db
    iframe
    iframe #
    ipureintro; exact ⟨Hok, Hwf⟩
  · ipureintro; exact Heq

/-- The batch lock's ghost share bounds the buffers' buckets. -/
theorem batchGhostAt_bound (γ : BNames) (P : BParams) (st : BSess) (free : Bool) (hP : P.Wf)
    (hst : sessWf P st) (c : Bool := false) :
    batchGhostAt (GF := GF) γ P st free c ⊢
      ⌜∀ i, (bkOf st.R.bks i).length + (bkOf st.W.bks i).length < bufBound⌝ := by
  unfold batchGhostAt bufRc
  iintro ⟨-, %n, %w, %u, -, -, -, -, -, -, -, ⟨%m, #Hm, %Hfit, %Hrb⟩, -⟩
  ihave %Hlt := preceipt_lt m $$ Hm
  ipureintro
  intro i
  have := Hfit i
  unfold bufBound
  omega

/-- **The buffers' receipt, read off the batch lock's ghost share** (persistent; 2026-11-22, step 2). -/
theorem batchGhostAt_bufRc (γ : BNames) (P : BParams) (st : BSess) (free : Bool) (c : Bool := false) :
    batchGhostAt (GF := GF) γ P st free c ⊢ batchGhostAt γ P st free c ∗ bufRc st := by
  unfold batchGhostAt
  iintro ⟨Hv, %n, %w, %u, Hr, Ha, Hm, Hu, Ho, Hk, Hfk, #Hbr, %Hok⟩
  iframe Hbr
  iframe Hv
  iexists n, w, u
  iframe
  iframe #
  ipureintro; exact Hok

/-- **A session's step that leaves both buffers** keeps their receipt. -/
theorem bufRc_congr {st st' : BSess} (hR : st'.R = st.R) (hW : st'.W = st.W) :
    bufRc (GF := GF) st ⊢ bufRc st' := by
  unfold bufRc bufFit
  rw [hR, hW]

/-- **The buffers' receipt bounds every bucket** below `bufBound` (2026-11-22, step 2). -/
theorem bufRc_bufBound (st : BSess) :
    bufRc (GF := GF) st ⊢ ⌜∀ i, (bkOf st.R.bks i).length + (bkOf st.W.bks i).length < bufBound⌝ := by
  unfold bufRc
  iintro ⟨%m, #Hm, %Hfit, %Hrb⟩
  ihave %Hlt := preceipt_lt m $$ Hm
  ipureintro
  intro i
  have := Hfit i
  unfold bufBound
  omega

/-- **A step that grows no bucket** (a commit drops the read buffer; a write-back moves entries from
the write buffer to the read buffer) keeps the buffers' receipt. -/
theorem bufRc_mono {st st' : BSess}
    (h : ∀ i, (bkOf st'.R.bks i).length + (bkOf st'.W.bks i).length ≤
      (bkOf st.R.bks i).length + (bkOf st.W.bks i).length) :
    bufRc (GF := GF) st ⊢ bufRc st' := by
  unfold bufRc
  iintro ⟨%m, #Hm, %Hfit, %Hrb⟩
  iexists m
  iframe Hm
  ipureintro
  exact ⟨fun i => Nat.le_trans (h i) (Hfit i), Hrb⟩

/-- **A put's receipt** (2026-11-22, step 2): the buffers fit `m`, the read buffer unchanged and each
bucket of the write buffer at most one longer: they fit `m + 1`, paid by the put's own Go step
(`⧖ (m + 1)`, `wp_raise_receipt`). -/
theorem bufRc_grow {st st' : BSess} (m : Nat) (hR : st'.R = st.R)
    (hW : ∀ i, (bkOf st'.W.bks i).length ≤ (bkOf st.W.bks i).length + 1)
    (hfit : bufFit st m) (hrb : receiptBound GF ≤ 2 ^ 60) :
    ⧖ (m + 1) ⊢ bufRc (GF := GF) st' := by
  unfold bufRc
  iintro #Hm
  iexists m + 1
  iframe Hm
  ipureintro
  refine ⟨fun i => ?_, hrb⟩
  have h1 := hfit i
  have h2 := hW i
  rw [hR]
  omega

/-- At a free lock, every put was written back. -/
theorem batchGhostAt_p0 (γ : BNames) (P : BParams) (st : BSess) :
    batchGhostAt (GF := GF) γ P st true ⊢ ⌜st.cnt.p0 = sint.nat st.pend⌝ := by
  unfold batchGhostAt
  iintro ⟨-, %n, %w, %u, -, -, -, -, -, -, -, -, %Hok⟩
  ipureintro
  exact (Hok.2.2.2.2.2.2.2.2.1 rfl).1

/-- The free lock's ghost share, taken by a session. -/
theorem batchGhostAt_take (γ : BNames) (P : BParams) (st : BSess) :
    batchGhostAt (GF := GF) γ P st true ⊢ batchGhost γ P st := by
  unfold batchGhost batchGhostAt batchViewQ
  iintro ⟨Hv, %n, %w, %u, Hr, Ha, Hm, Hu, Ho, Hk, Hfk, #Hbr, %Hok⟩
  iframe Hv
  iexists n, w, u
  iframe
  iframe #
  ipureintro
  unfold bgOk at Hok ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10, ht, -⟩ := Hok
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp, h10, ht, by simp⟩

/-- A slice a range of the writer returned, read under the batch lock in a state with the same
write transaction (`UnsafeRange`'s capability). -/
theorem batchLocked_rdB (γ : BNames) (P : BParams) (b : Loc) (st st' : BSess) (s : GoSlice)
    (v : GoString) (c : Bool := false) :
    rdB st.nm st.tx s v ∗ batchLocked γ P b st' c ∗ ⌜st'.tx = st.tx ∧ st'.nm = st.nm⌝ ⊢
      ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ batchLocked (GF := GF) γ P b st' c) := by
  iintro ⟨Hr, Hl, %Htx⟩
  obtain ⟨Htx, Hnm⟩ := Htx
  unfold rdB
  icases Hr with (#Hs | #Hs)
  · iexists DFrac.discard
    iframe Hs
    iintro -
    iexact Hl
  · unfold batchLocked batchLockedAt batchPhys
    icases Hl with ⟨%t, %db, #Ht, Hown, ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu⟩,
      Hg, %Hwf⟩
    rw [Htx, Hnm]
    icases ownWTx_live st.tx st.nm st'.C st'.S $$ Hwtx with ⟨%T, Hlive, Hback⟩
    icases txBytes_acc st.tx st.nm s v 1 T $$ [Hs Hlive] with ⟨%dq, Hsv, Hclose⟩
    · iframe Hlive
      iexact Hs
    iexists dq
    iframe Hsv
    iintro Hsv
    ispecialize Hclose $$ Hsv
    ispecialize Hback $$ Hclose
    iexists t, db
    iframe
    iframe #
    ipureintro
    exact Hwf

/-- A slice a transaction's read returned, read while a share `q` of the transaction is held. -/
theorem rdB_acc (γd : DBNames) (tx : Loc) (s : GoSlice) (v : GoString) (q : Qp)
    (T : bbolt.TxView) :
    rdB γd tx s v ∗ txLive tx γd q T ⊢
      ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ txLive (GF := GF) tx γd q T) := by
  iintro ⟨Hr, Hl⟩
  unfold rdB
  icases Hr with (#Hs | #Hs)
  · iexists DFrac.discard
    iframe Hs
    iintro -
    iexact Hl
  · iapply txBytes_acc tx γd s v q T
    iframe Hl
    iexact Hs

/-- **Two slices a range of the writer returned, read at once** under the batch lock in a state
with the same write transaction (the backend-compaction stage: the compaction job hashes a key and
its value together, mvcc's `rdCap2`): each read with half of bbolt's transaction. -/
theorem batchLocked_rdB2 (γ : BNames) (P : BParams) (b : Loc) (st st' : BSess)
    (s1 s2 : GoSlice) (v1 v2 : GoString) :
    rdB st.nm st.tx s1 v1 ∗ rdB st.nm st.tx s2 v2 ∗ batchLocked γ P b st' ∗ ⌜st'.tx = st.tx ∧ st'.nm = st.nm⌝ ⊢
      ∃ dq1 dq2 : DFrac, s1 ↦*{dq1} v1 ∗ s2 ↦*{dq2} v2 ∗
        (s1 ↦*{dq1} v1 -∗ s2 ↦*{dq2} v2 -∗ batchLocked (GF := GF) γ P b st') := by
  iintro ⟨Hr1, Hr2, Hl, %Htx⟩
  obtain ⟨Htx, Hnm⟩ := Htx
  unfold batchLocked batchLockedAt batchPhys
  icases Hl with ⟨%t, %db, #Ht, Hown, ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu⟩,
    Hg, %Hwf⟩
  rw [Htx, Hnm]
  icases ownWTx_live st.tx st.nm st'.C st'.S $$ Hwtx with ⟨%T, Hlive, Hback⟩
  have hf := (txLive_fractional (GF := GF) st.tx st.nm T).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hf
  icases hf.1 $$ Hlive with ⟨Hl1, Hl2⟩
  icases rdB_acc st.nm st.tx s1 v1 _ T $$ [$Hr1 $Hl1] with ⟨%dq1, Hs1, Hc1⟩
  icases rdB_acc st.nm st.tx s2 v2 _ T $$ [$Hr2 $Hl2] with ⟨%dq2, Hs2, Hc2⟩
  iexists dq1, dq2
  iframe Hs1 Hs2
  iintro Hs1 Hs2
  ispecialize Hc1 $$ Hs1
  ispecialize Hc2 $$ Hs2
  ihave Hlive := hf.2 $$ [$Hc1 $Hc2]
  ispecialize Hback $$ Hlive
  iexists t, db
  iframe
  iframe #
  ipureintro
  exact Hwf

/-! ## The batch lock held, with its window flag -/

/-- The batch lock's ghost share, held, with the `Unlock` window flag `win`. -/
def batchGhostW (γ : BNames) (P : BParams) (st : BSess) (win : Bool) (c : Bool := false) : IProp GF :=
  iprop((if win then batchViewQ0 γ P st else batchViewQ γ P st) ∗
    ∃ (n w u : Nat), ghostVar γ.rvs (1 : Qp).half (((st.C, st.R) : RView), win, st.nm) ∗
      ownTokAuth γ.wb n ∗ monoNatAuthOwn γ.wbc 1 w ∗ ghostVar γ.used (1 : Qp).half u ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      trkSide γ P st c ∗ fkHalf γ P st ∗ bufRc st ∗ ⌜bgOk P st false n w u⌝)

/-- The batch lock held in state `st`, with the window flag `win` (and the session's mode `c`, A1.5: a
claimed session's `Unlock` commits in mode `true`, its claimed deletes recorded). -/
def batchLockedW (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (win : Bool) (c : Bool := false) :
    IProp GF :=
  iprop(∃ (t db : Loc), bF go!"batchTx" b ↦□ t ∗ sync.ownMutex γ.mu (muOf t) ∗
    batchPhys γ P b t db st ∗ batchGhostW γ P st win c ∗ ⌜sessWf P st⌝)

theorem batchLocked_W (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (c : Bool := false) :
    batchLocked (GF := GF) γ P b st c ⊢ batchLockedW γ P b st false c := by
  unfold batchLockedW batchLocked batchLockedAt batchGhost batchGhostAt batchGhostW
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro H
  iexact H

/-! ## Paying for a commit -/

/-- What a commit gives back of the payment: the `run` goroutine's half of `γ.used`. -/
def payOut (γ : BNames) (stop : Bool) (m : Nat) : IProp GF :=
  if stop = false ∧ m = 1 then iprop(∃ u' : Nat, ghostVar γ.used (1 : Qp).half u') else iprop(True)

/-- The whole open token stops the backend (persistently). -/
theorem opn_stop (γ : BNames) :
    ⊢ dghostVar (GF := GF) γ.opn (DFrac.own (1 : Qp).half.half) false -∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false -∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half) false ==∗ bStopped γ := by
  iintro H1 H2 Ho
  icombine H1 H2 as H
  unfold bStopped
  imod dghostVar_update_halves true γ.opn false false $$ H Ho with ⟨H, -⟩
  iapply dghostVar_persist $$ H

/-- (I-B; D67 step 3b, ledger eae4cda9b37) **A post-lock hook's triple that does not read the shared read transaction,
lent the batch lock holder's view of it** (`rtHeldBL`, `LockInsideApply`'s hook arm): framed through, at every
transaction `rtx` and readers' state `rv`. What a caller whose hook needs no read passes to `LockInsideApply`. -/
theorem hookBL_of_triple (γ : BNames) (P : BParams) (b : Loc) (Pk Pre Q : IProp GF) (f : GoFunc) :
    iprop(□ {{ Pk ∗ Pre }} (App (Val #f) (Val #())) {{ RET #(); Q }}) ⊢
      □ (∀ (rtx : Loc) (rv : RView), {{ Pk ∗ Pre ∗ rtHeldBL γ P b rtx rv }} (App (Val #f) (Val #()))
        {{ RET #(); Q ∗ rtHeldBL γ P b rtx rv }}) := by
  iintro #H !> %rtx %rv !> %Φ ⟨HPk, Hpre, HR⟩ HΦ
  iapply H $$ [HPk Hpre]
  · iframe
  inext
  iintro HQ
  iapply HΦ
  iframe

/-- The protected client still pins the physical contents under the batch lock. -/
theorem batchLocked_rbCell (secured : Bool) (γ : BNames) (P : BParams) (b : Loc) (st : BSess)
    (n : GoString) (r : Data) :
    batchLocked (GF := GF) γ P b st ∗ rbCell secured γ n r ⊢
      batchLocked γ P b st ∗ rbCell secured γ n r ∗ ⌜∀ m, m = n → (rbData P st.S).lookup m = r.lookup m⌝ := by
  iintro ⟨Hl, Hc⟩
  ihave %he : ⌜(rbData P st.S).lookup n = r.lookup n⌝ $$ [Hl Hc]
  · iapply rbCell_batchLocked_agree secured γ P b st n r $$ [$Hl $Hc]
  iframe Hl Hc
  ipureintro; rintro m rfl; exact he

/-- The tracked client may reserve half of its part for the physical update. -/
abbrev batchTxBuffered.UnsafePut.specCell (secured : Bool) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo) (key value : GoSlice) (kb vb : GoString),
  P.has bi → 0 < kb.length → kb.length ≤ maxKeySize →
  sint.Z st.pend + 1 < 2 ^ 58 →
  (P.SB bi.name = true → (∀ kc vc, (bktOf st.C bi.name).lookup kc = some vc → strLt kc kb) ∧
    st.dl.lookup (bi.name, kb) = none ∧ P.KV kb) →
  (fkKey bi.name kb → P.FV vb) → (P.hvk bi.name kb = true → P.HV kb vb) →
  (P.hk bi.name kb = true → P.ok bi.name kb = false → st.cnt.hw = true) →
  ∀ (c k : Bool) {_hkc : k ≤ c},
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st c ∗ isBucket bk bi ∗ key ↦*□ kb ∗ value ↦*□ vb ∗ hkPut γ P bi.name kb st.S ∗ rbPutCell secured γ P bi.name st.S k ∗ fkPut γ bi.name kb }}
    (App (App (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"UnsafePut")) (Val #bk)) (Val #key)) (Val #value))
  {{ RET #(); ⌜kb.length + vb.length ≤ bbolt.bboltEntryMax⌝ ∗ batchLocked γ P b (st.put bi kb vb false k) c ∗ hkPut γ P bi.name kb (st.put bi kb vb false k).S ∗
      rbPutCell secured γ P bi.name (st.put bi kb vb false k).S k ∗ fkPut γ bi.name kb }}

/-- The tracked client may reserve half of its part for the physical update. -/
abbrev batchTxBuffered.UnsafeDelete.specCell (secured : Bool) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (st : BSess)
    (bk : GoInterface) (bi : BucketInfo) (key : GoSlice) (kb : GoString) (dk : DFrac) (own : Bool) (q : Qp),
  P.has bi → sint.Z st.pend + 1 < 2 ^ 58 → P.hk bi.name kb = false → ¬ fkKey bi.name kb →
  (P.SB bi.name = true → (sData P st.S).lookup (bi.name, kb) ≠ none →
    (vData P (st.C, st.R)).lookup (bi.name, kb) ≠ none) →
  ∀ (c k : Bool) {_hkc : k ≤ c},
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗
      bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st c ∗ isBucket bk bi ∗
      (if own then key ↦*{dk} kb else txBytes st.tx st.nm key kb) ∗
      rbPutCell secured γ P bi.name st.S k ∗ dlPut γ P bi.name ∗ srdPut γ P b bi.name q }}
    (App (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"UnsafeDelete")) (Val #bk)) (Val #key))
  {{ RET #(); batchLocked γ P b (st.del bi kb k) c ∗
      (if own then key ↦*{dk} kb else txBytes st.tx st.nm key kb) ∗ rbPutCell secured γ P bi.name (st.del bi kb k).S k ∗
      dlPut γ P bi.name ∗ srdPut γ P b bi.name q }}

end preds

end backend
end EtcdGrove
end Perennial
