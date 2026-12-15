/-
The backend's contract with its hooks' contract derived (2026-10-13, unit 8). Lean-first (no
Rocq counterpart); see `notes/decisions.md`, "The server's backend hook (unit 8)".

`isBackend γ P W Pk b` holds the hooks' contract (`hooksSpec`) of the backend's `hooks` field,
and a hook's own proof needs the backend's contract (its puts are the batch transaction's,
whose specs take `isBackend`): a cycle. `isBackendNH γ P W Pk b h` is `isBackend` without the
hooks' contract, the `hooks` field `h`; `isBackend_of_hooks` closes the cycle by Löb induction,
for a hook whose contract needs the backend only later (`▷ isBackend`: after the call's first
step, as `BackendHooks.OnPreCommitUnsafe`'s spec states it).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Spec.go_uber_org.zap.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **`isBackend` without the hooks' contract**: every fact of `isBackend γ P W Pk b`, the
`hooks` field holding `h`, but `hooksSpec` (persistent). What the backend's creator makes before
the hooks' contract is known. (backend-il item (i), ledger 2026-12-12 "the backend opener at a caller's `Pr` and
`Hk`"; I-B, I-L) At the lock's view-indexed resource `Pr` (`batchFree`, the commit invariant's private row). -/
def isBackendNH (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (h : GoInterface)
    (Hk : Data → IProp GF := fun _ => iprop(True))
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(□ ∃ (t rt tm db lg : Loc),
    bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗ bF go!"batchLimit" b ↦□ P.limit ∗
    bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ bF go!"hooks" b ↦□ h ∗ beOf t ↦□ b ∗
    rtmuOf (baseOf rt) ↦□ tm ∗
    (∃ γm, sync.isMutex γm (muOf t) (batchFree γ P W Pk b t Pr)) ∗
    sync.isRWMutexGuard (rmuOf (baseOf rt)) (rtRes γ P rt) ∗
    sync.isRWMutexGuard tm (fun q => tmTok γ q) ∗
    (∃ γm, sync.isMutex γm (cmuOf b) (cacheRes γ P b)) ∗ cacheInv γ ∗ metricsInv b ∗
    sync.isRWMutexGuard (bF go!"mu" b) (fun q => bF go!"db" b ↦{DFrac.own q} db) ∗
    isDB db γ.db ∗ ⌜P.Wf⌝ ∗ (∃ path : GoString, bDBAt γ db path ∗ dbFile db γ.db path) ∗
    -- (sweep repairs 1, B4) `ETCD_VERIFY` off
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗
    -- (I-B; D67 step 1b) the client's law of the committed hook keys
    hkcLaw γ P W Pk ∗
    -- (backend-snapshot B1) the commit invariant; (G1 (β)) in the backend's mode, with its tag
    (∃ md : BMode hlc GF, cmtInvM γ P W Pk md Hk Pr ∗ bModeTag γ md.tagOf))

instance isBackendNH_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (h : GoInterface) (Hk : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF) :
    Persistent (isBackendNH γ P W Pk b h Hk Pr) := by
  unfold isBackendNH; infer_instance

/-- **The backend with its hooks' contract derived**: from `isBackendNH` and the hooks'
contract of `h` given the backend later (`▷ isBackend`), by Löb induction. -/
theorem isBackend_of_hooks (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (h : GoInterface) {Hk : Data → IProp GF} {Pr : GMap GoString BktData → IProp GF} :
    isBackendNH γ P W Pk b h Hk Pr ∗
      □ (▷ isBackend γ P W Pk b Pr -∗ ∀ t : Loc, bF go!"batchTx" b ↦□ t -∗
        hooksSpec γ P Pk b t h Pr Hk) ⊢
      isBackend γ P W Pk b Pr := by
  iintro ⟨#Hnh, #Hhs⟩
  iloeb as IH
  iunfold isBackendNH at Hnh
  icases Hnh with ⟨%t, %rt, %tm, %db, %lg, #Ht, #Hrt, #Hl, #Hlg, #Hlgn, #Hh, #Hbe, #Htm, #Hm,
    #Hrm, #Htmg, #Hcm, #Hci, #Hmi, #Hmu, #Hdb, %HP, #Hdbf, #Hv, #Hhkc, #Hcmt⟩
  ihave #Hs := Hhs $$ IH %t Ht
  ihave #HsH := hooksSpecH_of_hooksSpec γ P Pk b t h Pr Hk $$ Hs
  icases Hcmt with ⟨%md, #Hc, #Htg⟩
  iunfold isBackend
  iunfold isBackendXH
  iintro !>
  iexists t, rt, tm, db, lg, h, Pk, iprop(True), Hk
  iframe Ht Hrt Hl Hlg Hlgn Hh Hbe Htm HsH Hm Hrm Htmg Hcm Hci Hmi Hmu Hdb Hdbf Hv Hhkc
  isplitr
  · iintro !> - HPk; iexact HPk
  isplitr
  · ipureintro; exact HP
  iexists md
  iframe Htg
  iapply cmtInvMH_PkR
  iexact Hc

/-- (D11 (b) layer 2, ledger 2026-12-11 "the backend's commit chain", the constructor-chain amendment) **`isBackend_of_hooks`
at its named held resources**: a backend made by Löb from its hooks' contract hands the lock's resource back whole,
held `Pk` and give-back `True` (`isBackendS … Pk iprop(True)`). It formalizes the developer's invariant that the
pre-commit hook (`OnPreCommitUnsafe`) runs inside the committer's lock session and returns what the lock holds. -/
theorem isBackendS_of_hooks (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (h : GoInterface) {Hk : Data → IProp GF} {Pr : GMap GoString BktData → IProp GF} :
    isBackendNH γ P W Pk b h Hk Pr ∗
      □ (▷ isBackend γ P W Pk b Pr -∗ ∀ t : Loc, bF go!"batchTx" b ↦□ t -∗
        hooksSpec γ P Pk b t h Pr Hk) ⊢
      isBackendS γ P W Pk Pk iprop(True) b Pr Hk := by
  iintro ⟨#Hnh, #Hhs⟩
  iloeb as IH
  iunfold isBackendNH at Hnh
  icases Hnh with ⟨%t, %rt, %tm, %db, %lg, #Ht, #Hrt, #Hl, #Hlg, #Hlgn, #Hh, #Hbe, #Htm, #Hm,
    #Hrm, #Htmg, #Hcm, #Hci, #Hmi, #Hmu, #Hdb, %HP, #Hdbf, #Hv, #Hhkc, #Hcmt⟩
  ihave #IH' : ▷ isBackend γ P W Pk b Pr $$ []
  · inext
    iapply isBackendS_isBackend γ P W Pk Pk iprop(True) b Pr (Hk := Hk)
    iexact IH
  ihave #Hs := Hhs $$ IH' %t Ht
  ihave #HsH := hooksSpecH_of_hooksSpec γ P Pk b t h Pr Hk $$ Hs
  icases Hcmt with ⟨%md, #Hc, #Htg⟩
  iunfold isBackendS
  iintro !>
  iexists t, rt, tm, db, lg, h
  iframe Ht Hrt Hl Hlg Hlgn Hh Hbe Htm HsH Hm Hrm Htmg Hcm Hci Hmi Hmu Hdb Hdbf Hv Hhkc
  isplitr
  · iintro !> - HPk; iexact HPk
  isplitr
  · ipureintro; exact HP
  iexists md
  iframe Htg
  iapply cmtInvMH_PkR
  iexact Hc

end defs

end backend
end EtcdGrove
end Perennial
