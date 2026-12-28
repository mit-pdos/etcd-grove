/-
**The reads no older than a published index** (the auth plan's E3g, 2026-10-27; `notes/decisions.md`,
"E3g of the auth plan"). The checks' specs give their verdict at *some* recorded state per read (S3:
`permVerdict`), which cannot rule out a read checked against a state from before the reader's own
observation (the boot state, auth disabled). The user chose (2026-10-27) the reads' freshness as a
monotone lower bound, like the KV reads' revision floor: a reader holding a lower bound `i` of the
history's published index (`authPubLb`, every state up to `i` committed to the backend) has its
check's verdict at states no older than `i`. This file states it for the backend's read side
(`lockedReadTx`, over the read contract's third clause, `authReadTxOk`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__lockedReadTx

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth

namespace auth

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- **A locked read transaction no older than the index `i`** (the auth plan's E3g): as
`authReadTxLocked`, each bucket of its view recorded at an index at least `i` (`authViewSnapFrom`). -/
def authReadTxLockedFrom (tx : GoInterface) (R : IProp GF) (M : AuthMode) (i : Nat) : IProp GF :=
  iprop(∃ ti : GoInterfaceOk, ⌜tx = GoInterface.ok ti⌝ ∗
    ∃ (v : BkView) (Hs : BkView → IProp GF), Hs v ∗ authViewSnapFrom M i v ∗
      authTxReadsV ti R Hs)

end defs

end auth

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `as.lockedReadTx()` for a reader holding a lower bound `i` of the published index: the locked
read transaction is at a state no older than `i` (`authReadTxLockedFrom`). Only after `IsAuthEnabled()`
answered true (`enabledVerdict M true`, which every caller already holds: `isOpPermitted`'s and
`IsAdminPermitted`'s fresh variants return before it when auth is disabled; no-mode N3 m5a, 2026-12-06, until then `⌜M.isOn = true⌝`, #89 1d.2
N1: see `lockedReadTx.spec`). -/
abbrev auth.authStore.lockedReadTx.specLb : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : auth.AuthMode) (i : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      beRd st R M ∗ R ∗ authPubLbM M i ∗ enabledVerdict M true }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"lockedReadTx")) (Val #()))
  {{ (tx err : GoInterface), RET (PairV #tx #err); beRd st R M ∗
      ((⌜err = GoInterface.nil⌝ ∗ authReadTxLockedFrom tx R M i) ∨
       (⌜tx = GoInterface.nil⌝ ∗ authStopped M err ∗ R)) }}

end spec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

theorem auth.authStore.lockedReadTx.wp_proofLb :
    auth.authStore.lockedReadTx.specLb (GF := GF) (hG := hG) := by
  intro st R M i
  wp_start as ⟨#Hinv, Hrd, HR, #Hlb, #Hev⟩
  ihave %HMon := enabledVerdict_true_isOn M $$ Hev
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold authInv at Hinv
  icases Hinv with ⟨%Hst, -, -, -, -, -, -⟩
  iunfold beRd at Hrd
  icases Hrd with ⟨Hrd, Htk⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RLock $$ [$Hrd] as ⟨Hlk, HP⟩
  iunfold beP at HP
  icases HP with ⟨%be, %c, Hbe, Hcl, HP⟩
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave ⟨%eS, #HeS⟩ := errStopped_get $$ Herrs
  wp_auto
  rcases c with _ | _
  rotate_left
  · -- closed: no transaction
    simp only [↓reduceIte]
    icases HP with ⟨#Hsh, #Hsci⟩
    (try wp_auto)
    wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hbe Hcl] as Hrd
    · inext; iunfold beP; iexists be, true; simp only [↓reduceIte]; iframe Hbe Hcl Hsh Hsci
    (try wp_auto)
    iapply HΦ
    iunfold beRd
    iframe Hrd Htk
    iright
    iframe HR
    isplitr
    · ipureintro; rfl
    iunfold authStopped
    iframe Hsh Hev Hsci
    iexists eS; iframe HeS; ipureintro; rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases HP with ⟨%γc, #Hbeok, Hcu⟩
  ihave #Hbeok' := beOkM_ok _ _ _ _ HMon $$ Hbeok
  iunfold authBackendOk at Hbeok'
  icases Hbeok' with ⟨%bi, %Hbi, #HRT⟩
  subst Hbi
  wp_auto
  wp_apply HRT as %tx Htx
  ihave Htx := authReadTxOk_rd _ R M γc $$ Htx
  icases Htx with ⟨%ti, %Hti, %Hs, -, #HRF, #Hreads⟩
  subst Hti
  wp_auto
  wp_bind (App (Val #(methods ti.ty go!"RLock" ti.v)) (Val #()))
  -- (R-D2, 2026-11-04) the currency, lent through the store's invariant with the reader's ticket
  imod (beCurM_lend M γc) $$ Hcu Htk Hev with ⟨%q, Hc, Hback⟩
  iapply HRF $$ %i %q [HR Hc]
  · iframe HR Hlb Hc
  inext
  iintro ⟨%sta, Htok, #Hsnap, Hc⟩
  imod Hback $$ Hc with ⟨Hcu, Htk⟩
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hbe Hcl Hcu] as Hrd
  · inext; iunfold beP; iexists _, false; simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hbe Hcl; iexists γc; iframe Hbeok Hcu
  iapply HΦ
  iunfold beRd
  iframe Hrd Htk
  ileft
  isplitr
  · ipureintro; rfl
  iunfold authReadTxLockedFrom
  iexists ti
  isplitr
  · ipureintro; rfl
  iexists sta, Hs
  iframe Htok
  iframe #

end proof
