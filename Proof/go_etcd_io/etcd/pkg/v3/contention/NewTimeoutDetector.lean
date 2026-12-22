/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/contention/NewTimeoutDetector.lean` (contention-noax,
2026-12-04; from 2026-11-24 until then the trust-boundary axiom over the names-only package). The
detector's mutex guards `records` (`tdLockInv`); `Reset` and `Observe` are proved here, inside
`isRNTimeoutDetector`'s triples, from the mutex and the init facts the constructor's precondition gives.
Callees: Perennial's `sync.Mutex`, `time.Now`, `(*time.Time).Sub` and map results, used directly.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.contention.NewTimeoutDetector
public import Perennial.Proof.sync.Results
public import Perennial.Proof.time.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The address of `td.mu`. -/
abbrev tdMuAddr (td : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.pkg.v3.contention.TimeoutDetector go!"mu" td

/-- The address of `td.records`. -/
abbrev tdRecAddr (td : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.pkg.v3.contention.TimeoutDetector go!"records" td

/-- The address of `td.maxDuration`. -/
abbrev tdMaxAddr (td : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.pkg.v3.contention.TimeoutDetector go!"maxDuration" td

end addrs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- What `td.mu` guards: the field `records` and the map it holds. -/
def tdLockInv (td : Loc) : IProp GF :=
  iprop(∃ (mref : Loc) (M : GMap w64 time.Time), tdRecAddr td ↦ mref ∗ mref ↦$ M)

/-- The detector: its mutex, and its `maxDuration` (read-only). -/
def tdOk (td : Loc) : IProp GF :=
  iprop(∃ d : time.Duration, (∃ γm, sync.isMutex γm (tdMuAddr td) (tdLockInv td)) ∗ tdMaxAddr td ↦□ d)

instance tdOk_persistent (td : Loc) : Persistent (tdOk (GF := GF) td) := by
  unfold tdOk; infer_instance

theorem contention.TimeoutDetector.Reset.wp_proofTdOk (td : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.contention ∗ tdOk td }}
      (App (Val (td @!! go.GoType.PointerType go_etcd_io.etcd.pkg.v3.contention.TimeoutDetector.ty
        @!! go!"Reset")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as #Htd
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold tdOk at Htd
  icases Htd with ⟨%d, #Hmu, #Hmax⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold tdLockInv at HR
  icases HR with ⟨%mref, %M, Hrec, Hm⟩
  wp_apply (wp_map_make1 (K := w64) (V := time.Time)) as %mref' Hm'
  wp_apply sync.Mutex.wp_Unlock _ _ (tdLockInv td) $$ [$Hmu $Hlk Hrec Hm']
  · inext; iunfold tdLockInv; iexists _, _; isplitl [Hrec]; iexact Hrec; iexact Hm'
  (try wp_auto)
  iapply HΦ
  (try itrivial)

theorem contention.TimeoutDetector.Observe.wp_proofTdOk (td : Loc) (to : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.contention ∗ tdOk td }}
      (App (Val (td @!! go.GoType.PointerType go_etcd_io.etcd.pkg.v3.contention.TimeoutDetector.ty
        @!! go!"Observe")) (Val #to))
    {{ (ok : Bool) (d : time.Duration), RET (PairV #ok #d); True }} := by
  wp_start as #Htd
  imod machineClockLb_min with #Hmclk
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  iunfold tdOk at Htd
  icases Htd with ⟨%dmax, #Hmu, #Hmax⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold tdLockInv at HR
  icases HR with ⟨%mref, %M, Hrec, Hm⟩
  (try wp_auto)
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %tnow -
  (try wp_auto)
  wp_apply wp_map_lookup2 $$ [$Hm] as Hm
  cases hM : M !! to with
  | some pt =>
    (try simp only [Option.isSome_some, Option.getD_some, decide_true])
    (try wp_auto)
    wp_apply time.Time.wp_ptr_Sub $$ [$now] as %dd now
    (try wp_auto)
    wp_if_destruct
    all_goals
      (try wp_auto)
      wp_apply wp_mapInsert $$ [$Hm] as Hm
      wp_apply sync.Mutex.wp_Unlock _ _ (tdLockInv td) $$ [$Hmu $Hlk Hrec Hm]
      · inext; iunfold tdLockInv; iexists _, _; isplitl [Hrec]; iexact Hrec; iexact Hm
      (try wp_auto)
      iapply HΦ
      (try itrivial)
  | none =>
    (try simp only [Option.isSome_none, Option.getD_none, decide_false, Bool.false_eq_true])
    (try wp_auto)
    wp_apply wp_mapInsert $$ [$Hm] as Hm
    wp_apply sync.Mutex.wp_Unlock _ _ (tdLockInv td) $$ [$Hmu $Hlk Hrec Hm]
    · inext; iunfold tdLockInv; iexists _, _; isplitl [Hrec]; iexact Hrec; iexact Hm
    (try wp_auto)
    iapply HΦ
    (try itrivial)

theorem contention.NewTimeoutDetector.wp_proof :
    contention.NewTimeoutDetector.spec (GF := GF) (hG := hG) := by
  intro d
  wp_start as -
  iapply wp_fupd
  (try wp_auto)
  wp_apply (wp_map_make1 (K := w64) (V := time.Time)) as %mref Hm
  irename «$r0» => Htd
  generalize «$r0_ptr» = td at *
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Htd
  iStructNamed Htd
  ipersist maxDuration
  imod sync.init_Mutex (tdLockInv td) ⊤ (tdMuAddr td) $$ mu [records Hm] with #Hmu
  · inext; iunfold tdLockInv; iexists _, ∅; isplitl [records]; iexact records; iexact Hm
  imodintro
  iapply HΦ
  iunfold isRNTimeoutDetector
  ihave #Hok : tdOk td $$ []
  · iunfold tdOk; iexists _; isplitr; iexact Hmu; iexact maxDuration
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iintro !> %Φ' !> - HΦ'
    wp_apply contention.TimeoutDetector.Reset.wp_proofTdOk td $$ [$Hok]
    iapply HΦ'
    (try itrivial)
  · iintro !> %to %Φ' !> - HΦ'
    wp_apply contention.TimeoutDetector.Observe.wp_proofTdOk td to $$ [$Hok] as %ok %dd -
    iapply HΦ'
    (try itrivial)

end proof

end EtcdGrove
end Perennial
