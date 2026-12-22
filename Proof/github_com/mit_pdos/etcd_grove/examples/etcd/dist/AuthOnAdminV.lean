/- Lean-first (no Rocq counterpart).

**The auth-on view's Auth admin entries** (#84 part 2, AO2 group 1, `notes/p2-AO.md` §1): the entries
`etcdSvcOn Γ mid` will hold at `/etcdserverpb.Auth/{UserAdd, UserGrantRole, RoleAdd, RoleGrantPermission,
AuthEnable}` (not yet in `etcdSvc`: AO3), each the member's `v3rpc.etcd…SpecW` text at the view's names
(`AuthOnView`'s vocabulary: `histAuV`, `adminRepliedV`, `hdrBindV` at `Γ.kv` and its requested log
`Γ.kv.rlog`; no TLS identity; nothing of a member's names). Both directions, per entry:

- `…_M` (server): a caller of the entry meets the member's spec, its continuation under an update (the reply's
  committed prefix converted to the requested one, `adminReplied_V`). Hypotheses: the member's auth mode is
  `.on (Γ.au mid)`, its KV names congruent to the view's with its history (`kvCongr`, `hist`), its requested
  log the view's, the KV start at or below raft's (`hc`), and the persistent `□ (T -∗ False)` (`memberUpOn`'s),
  `R1Upd` (R1 restated, a member fact owed by M1/M2) and `srvRaftLogInv`. AO3 discharges the update in the
  continuation through the run's post.
- `…_D` (client): the `authd` axiom's premises (its `histAu` at `userOk P`, `outTokOk P om`, `γR.raft.log =
  Γ.kv.rlog`) and an attempt's token fact (`tokAttV`, from `attemptTokOk_elim` at C1's corrected `userTokAt`) give the
  entry's precondition, with the continuation that turns the entry's reply, at the member that served it, into
  the axiom's post (`adminRepliedD`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnView

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section entries
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The entries -/

-- (moved to `SvcOnDefs.lean`, #84 part 2 AO3: the table's entries, heap-free)

/-! ## Server side: a caller of an entry meets the member's spec -/

/-- The member facts the server side takes (persistent). -/
abbrev memberAdmV (T : IProp GF) (ρ : ReqNames) (Γ : DistView) (mid : w64) : IProp GF :=
  iprop(□ (T -∗ False) ∗ R1Upd (Γ.au mid) Γ.cl ∗ srvRaftLogInv ρ.raft)

/-- The continuation: the entry's, told the view's reply, is the member's under an update. -/
theorem adminCont_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Φ : Unit → IProp GF) :
    memberAdmV T ρ Γ mid ∗ (adminRepliedV Γ.kv.rlog Γ.cl Γ.kv tok rq Q L₀ -∗ Φ ()) ⊢
      (v3rpc.adminReplied T E ρ tok rq Q L₀ -∗ |={⊤}=> Φ ()) := by
  iintro ⟨⟨#HT, #HR, #Hinv⟩, Hk⟩ Hr
  imod (adminReplied_V T E ρ (Γ.au mid) Γ.kv hM hk hh hr hc Γ.cl tok rq Q L₀) $$ [Hr] with Hr
  · iframe HT HR Hinv Hr
  imodintro
  iapply Hk $$ Hr

theorem etcdUserAddSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md m Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdUserAddSpecV Γ md m Φ Ψe ⊢
      v3rpc.etcdUserAddSpecW T E ρ md m (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md m Φ Ψe
  unfold etcdUserAddSpecV v3rpc.etcdUserAddSpecW
  iintro ⟨⟨#HT, #HR, #Hinv⟩, %Q, %L₀, %Hl, #HL₀, Hau, Hk⟩
  iexists Q, L₀, iprop(∀ um : apply.UserAddModel, ⌜um.name = m.name ∧ um.noPassword = false ∧ um.pwSure⌝ →
        histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrUserAdd um) Q)
  isplitr
  · ipureintro; exact Hl
  isplitl []
  · iunfold srvReqLogLb; rw [hr]; iexact HL₀
  iframe Hau
  isplitl []
  · iapply (authHistAuRF_of_V T E ρ (Γ.au mid) Γ.kv hM hk hh hr Γ.cl)
    iframe HT HR
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro Hr
    iunfold v3rpc.userAddReplied at Hr
    icases Hr with ⟨%um, %hum, #Hr⟩
    imod (adminReplied_V T E ρ (Γ.au mid) Γ.kv hM hk hh hr hc Γ.cl _ _ Q L₀) $$ [Hr] with #Hr
    · iframe HT HR Hinv Hr
    imodintro
    iapply Hk
    unfold userAddRepliedV
    iexists um
    iframe Hr
    ipureintro; exact hum
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

/-- The four admin entries of one request: their member→entry step. -/
theorem adminSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Φ : Unit → IProp GF) :
    memberAdmV T ρ Γ mid ∗ monoListLbOwn Γ.kv.rlog L₀ ∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl tok) rq Q ∗
        (adminRepliedV Γ.kv.rlog Γ.cl Γ.kv tok rq Q L₀ -∗ Φ ()) ⊢
      srvReqLogLb ρ.raft L₀ ∗ v3rpc.authHistAuT T E ρ tok rq Q ∗
        (v3rpc.adminReplied T E ρ tok rq Q L₀ -∗ |={⊤}=> Φ ()) := by
  iintro ⟨⟨#HT, #HR, #Hinv⟩, #HL₀, Hau, Hk⟩
  isplitl []
  · iunfold srvReqLogLb; rw [hr]; iexact HL₀
  isplitr [Hk]
  · iapply (authHistAuT_of_V T E ρ (Γ.au mid) Γ.kv hM hk hh hr Γ.cl)
    isplitl []
    · iframe HT HR
    iexact Hau
  iapply (adminCont_M T E ρ Γ mid hM hk hh hr hc tok rq Q L₀ Φ)
  isplitl []
  · isplitl []
    · imodintro; iexact HT
    isplitl []
    · iexact HR
    iexact Hinv
  iexact Hk

/-- An admin entry of one request, from its lower bound on: the member's from the view's, with the client's resource
the view's update (#101 item 6, 2026-12-22). The error outcome is the view's own, `adminErrBack` at the same
update. -/
theorem adminSpecVR_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Φ : Unit → IProp GF)
    (Ψe : GoString → IProp GF) :
    memberAdmV T ρ Γ mid ∗ monoListLbOwn Γ.kv.rlog L₀ ∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl tok) rq Q ∗
        ((adminRepliedV Γ.kv.rlog Γ.cl Γ.kv tok rq Q L₀ -∗ Φ ()) ∧
          adminErrBack (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl tok) rq Q) Ψe) ⊢
      srvReqLogLb ρ.raft L₀ ∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl tok) rq Q ∗
        v3rpc.authHistAuR T E ρ tok rq Q (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl tok) rq Q) ∗
        ((v3rpc.adminReplied T E ρ tok rq Q L₀ -∗ |={⊤}=> Φ ()) ∧
          adminErrBack (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl tok) rq Q) Ψe) := by
  iintro ⟨⟨#HT, #HR, #Hinv⟩, #HL₀, Hau, Hk⟩
  isplitl []
  · iunfold srvReqLogLb; rw [hr]; iexact HL₀
  iframe Hau
  isplitl []
  · iapply (authHistAuR_of_V T E ρ (Γ.au mid) Γ.kv hM hk hh hr Γ.cl)
    iframe HT HR
  isplit
  · icases Hk with ⟨Hk, -⟩
    iapply (adminCont_M T E ρ Γ mid hM hk hh hr hc tok rq Q L₀ Φ)
    isplitl []
    · isplitl []
      · imodintro; iexact HT
      isplitl []
      · iexact HR
      iexact Hinv
    iexact Hk
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem etcdUserGrantRoleSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md ur Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdUserGrantRoleSpecV Γ md ur Φ Ψe ⊢
      v3rpc.etcdUserGrantRoleSpecW T E ρ md ur (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md ur Φ Ψe
  unfold etcdUserGrantRoleSpecV v3rpc.etcdUserGrantRoleSpecW
  iintro ⟨#HM, %Q, %L₀, %Hl, H⟩
  iexists Q, L₀, (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrUserGrantRole ur.1 ur.2) Q)
  isplitr
  · ipureintro; exact Hl
  iapply (adminSpecVR_M T E ρ Γ mid hM hk hh hr hc _ _ Q L₀ Φ Ψe)
  iframe HM H

/-- `adminSpecVR_M` for an entry that replies with any content `c`. -/
theorem adminSpecVR_M_any {C : Type} (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Φ : C → IProp GF)
    (Ψe : GoString → IProp GF) :
    memberAdmV T ρ Γ mid ∗ monoListLbOwn Γ.kv.rlog L₀ ∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl tok) rq Q ∗
        ((∀ c : C, adminRepliedV Γ.kv.rlog Γ.cl Γ.kv tok rq Q L₀ -∗ Φ c) ∧
          adminErrBack (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl tok) rq Q) Ψe) ⊢
      srvReqLogLb ρ.raft L₀ ∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl tok) rq Q ∗
        v3rpc.authHistAuR T E ρ tok rq Q (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl tok) rq Q) ∗
        ((∀ c : C, v3rpc.adminReplied T E ρ tok rq Q L₀ -∗ |={⊤}=> Φ c) ∧
          adminErrBack (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl tok) rq Q) Ψe) := by
  iintro ⟨#HM, #HL₀, Hau, Hk⟩
  ihave ⟨HL, Hau, HR, Hk⟩ := adminSpecVR_M T E ρ Γ mid hM hk hh hr hc tok rq Q L₀ (fun _ => iprop(∀ c : C, Φ c)) Ψe
    $$ [Hau Hk]
  · iframe HM HL₀ Hau
    isplit
    · icases Hk with ⟨Hk, -⟩
      iintro Hr %c
      iapply Hk $$ %c Hr
    · icases Hk with ⟨-, Hk⟩
      iexact Hk
  iframe HL Hau HR
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro %c Hr
    imod Hk $$ Hr with Hk
    imodintro
    iapply Hk
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem etcdRoleAddSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md name Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdRoleAddSpecV Γ md name Φ Ψe ⊢
      v3rpc.etcdRoleAddSpecW T E ρ md name (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md name Φ Ψe
  unfold etcdRoleAddSpecV v3rpc.etcdRoleAddSpecW
  iintro ⟨#HM, %Q, %L₀, %Hl, H⟩
  iexists Q, L₀, (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrRoleAdd name) Q)
  isplitr
  · ipureintro; exact Hl
  iapply (adminSpecVR_M T E ρ Γ mid hM hk hh hr hc _ _ Q L₀ Φ Ψe)
  iframe HM H

theorem etcdRoleGrantPermissionSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md nw Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdRoleGrantPermissionSpecV Γ md nw Φ Ψe ⊢
      v3rpc.etcdRoleGrantPermissionSpecW T E ρ md nw (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md nw Φ Ψe
  unfold etcdRoleGrantPermissionSpecV v3rpc.etcdRoleGrantPermissionSpecW
  iintro ⟨#HM, %Q, %L₀, %Hl, H⟩
  iexists Q, L₀, (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrRoleGrantPermission nw.1 (some nw.2)) Q)
  isplitr
  · ipureintro; exact Hl
  iapply (adminSpecVR_M T E ρ Γ mid hM hk hh hr hc _ _ Q L₀ Φ Ψe)
  iframe HM H

theorem etcdAuthEnableSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md x Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdAuthEnableSpecV Γ md x Φ Ψe ⊢
      v3rpc.etcdAuthEnableSpecW T E ρ md x (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md x Φ Ψe
  unfold etcdAuthEnableSpecV v3rpc.etcdAuthEnableSpecW
  iintro ⟨#HM, %Q, %L₀, H⟩
  iexists Q, L₀, (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) irrAuthEnable Q)
  iapply (adminSpecVR_M T E ρ Γ mid hM hk hh hr hc _ _ Q L₀ Φ Ψe)
  iframe HM H

theorem etcdAuthDisableSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md m Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdAuthDisableSpecV Γ md m Φ Ψe ⊢
      v3rpc.etcdAuthDisableSpecW T E ρ md m (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md m Φ Ψe
  unfold etcdAuthDisableSpecV v3rpc.etcdAuthDisableSpecW
  iintro ⟨#HM, %Q, %L₀, H⟩
  iexists Q, L₀, (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) irrAuthDisable Q)
  iapply (adminSpecVR_M_any T E ρ Γ mid hM hk hh hr hc _ _ Q L₀ Φ Ψe)
  iframe HM H

theorem etcdUserDeleteSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md m Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdUserDeleteSpecV Γ md m Φ Ψe ⊢
      v3rpc.etcdUserDeleteSpecW T E ρ md m (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md m Φ Ψe
  unfold etcdUserDeleteSpecV v3rpc.etcdUserDeleteSpecW
  iintro ⟨#HM, %Q, %L₀, H⟩
  iexists Q, L₀, (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrUserDelete m.name) Q)
  iapply (adminSpecVR_M_any T E ρ Γ mid hM hk hh hr hc _ _ Q L₀ Φ Ψe)
  iframe HM H

theorem etcdUserRevokeRoleSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md m Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdUserRevokeRoleSpecV Γ md m Φ Ψe ⊢
      v3rpc.etcdUserRevokeRoleSpecW T E ρ md m (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md m Φ Ψe
  unfold etcdUserRevokeRoleSpecV v3rpc.etcdUserRevokeRoleSpecW
  iintro ⟨#HM, %Q, %L₀, H⟩
  iexists Q, L₀, (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrUserRevokeRole m.name m.role) Q)
  iapply (adminSpecVR_M_any T E ρ Γ mid hM hk hh hr hc _ _ Q L₀ Φ Ψe)
  iframe HM H

theorem etcdRoleRevokePermissionSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md m Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdRoleRevokePermissionSpecV Γ md m Φ Ψe ⊢
      v3rpc.etcdRoleRevokePermissionSpecW T E ρ md m (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md m Φ Ψe
  unfold etcdRoleRevokePermissionSpecV v3rpc.etcdRoleRevokePermissionSpecW
  iintro ⟨#HM, %Q, %L₀, H⟩
  iexists Q, L₀, (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrRoleRevokePermission m.role m.key m.rangeEnd) Q)
  iapply (adminSpecVR_M_any T E ρ Γ mid hM hk hh hr hc _ _ Q L₀ Φ Ψe)
  iframe HM H

theorem etcdRoleDeleteSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md m Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdRoleDeleteSpecV Γ md m Φ Ψe ⊢
      v3rpc.etcdRoleDeleteSpecW T E ρ md m (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md m Φ Ψe
  unfold etcdRoleDeleteSpecV v3rpc.etcdRoleDeleteSpecW
  iintro ⟨#HM, %Q, %L₀, H⟩
  iexists Q, L₀, (histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrRoleDelete m.role) Q)
  iapply (adminSpecVR_M_any T E ρ Γ mid hM hk hh hr hc _ _ Q L₀ Φ Ψe)
  iframe HM H

theorem etcdUserChangePasswordSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md m Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdUserChangePasswordSpecV Γ md m Φ Ψe ⊢
      v3rpc.etcdUserChangePasswordSpecW T E ρ md m (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md m Φ Ψe
  unfold etcdUserChangePasswordSpecV v3rpc.etcdUserChangePasswordSpecW
  iintro ⟨⟨#HT, #HR, #Hinv⟩, %Q, %L₀, #HL₀, Hau, Hk⟩
  iexists Q, L₀, iprop(∀ cm : apply.ChangePasswordModel, ⌜changePwProposed m.name m.password m.hashedPassword cm⌝ →
        histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) (irrUserChangePassword cm) Q)
  isplitl []
  · iunfold srvReqLogLb; rw [hr]; iexact HL₀
  iframe Hau
  isplitl []
  · iapply (authHistAuRF_of_V T E ρ (Γ.au mid) Γ.kv hM hk hh hr Γ.cl)
    iframe HT HR
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro %c Hr
    iunfold v3rpc.changePwReplied at Hr
    icases Hr with ⟨%cm, %hcm, #Hr⟩
    imod (adminReplied_V T E ρ (Γ.au mid) Γ.kv hM hk hh hr hc Γ.cl _ _ Q L₀) $$ [Hr] with #Hr
    · iframe HT HR Hinv Hr
    imodintro
    iapply Hk $$ %c
    unfold changePwRepliedV
    iexists cm
    iframe Hr
    ipureintro; exact hcm
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

/-! ## Client side: an `authd` axiom's premises give the entry's precondition, its reply the axiom's post -/

/-- **The `authd` admin post at any member that served the call** (what the client's continuation is told:
the member comes from the run, `servedBy`). -/
def adminPostD [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(∀ mid : w64, servedBy eps Γ mid -∗ adminRepliedD eps Γ γR P rq Q)

/-- The client's continuation: the view's reply gives the `authd` post at the member that served it. -/
theorem adminCont_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (tok : Option GoString) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF)
    (L₀ : List EntryModel) :
    tokAttV Γ.cl P om tok ⊢
      (adminRepliedV Γ.kv.rlog Γ.cl Γ.kv tok rq Q L₀ -∗ adminPostD eps Γ γR P rq Q) := by
  unfold adminPostD
  iintro #Ha #Hr %mid Hs
  iapply (adminRepliedD_of_V eps Γ γR hr P om ho mid tok rq Q L₀)
  iframe Hs Ha Hr

theorem etcdUserAddSpecV_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (md : GrpcMd) (m : UserAddW) (Q : List auth.AuthState → IProp GF)
    (L₀ : List EntryModel) (Ψe : GoString → IProp GF) (hl : m.name.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.cl P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        □ (∀ um : apply.UserAddModel, ⌜um.name = m.name ∧ um.noPassword = false⌝ →
          histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserAdd um) Q) ⊢
      etcdUserAddSpecV Γ md m
        (fun _ => iprop(∀ mid : w64, servedBy eps Γ mid -∗ ∃ um : apply.UserAddModel,
          ⌜um.name = m.name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
          adminRepliedD eps Γ γR P (irrUserAdd um) Q)) Ψe := by
  unfold etcdUserAddSpecV
  iintro ⟨#HΨe, #Ha, #HL₀, #Hau⟩
  iexists Q, L₀
  isplitr
  · ipureintro; exact hl
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL₀; iexact HL₀
  isplitr
  · iintro %um %hum
    iapply (histAuV_of_D γR Γ.kv hr P om ho Γ.cl _ _ Q)
    iframe Ha
    iapply Hau; ipureintro; exact ⟨hum.1, hum.2.1⟩
  iapply adminErrBack_of_all
  isplitr
  · iintro #Hr %mid Hs
    iapply (userAddRepliedD_of_V eps Γ γR hr P om ho mid _ m.name Q L₀)
    iframe Hs Ha Hr
  iexact HΨe

/-- The four admin entries of one request: their client step. -/
theorem adminSpecV_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (tok : Option GoString) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF)
    (L₀ : List EntryModel) :
    tokAttV Γ.cl P om tok ∗ srvReqLogLb γR L₀ ∗ histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ⊢
      monoListLbOwn Γ.kv.rlog L₀ ∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl tok) rq Q ∗
        (adminRepliedV Γ.kv.rlog Γ.cl Γ.kv tok rq Q L₀ -∗ adminPostD eps Γ γR P rq Q) := by
  iintro ⟨#Ha, #HL₀, #Hau⟩
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL₀; iexact HL₀
  isplitl []
  · iapply (histAuV_of_D γR Γ.kv hr P om ho Γ.cl tok rq Q)
    iframe Ha Hau
  iapply (adminCont_D eps Γ γR hr P om ho tok rq Q L₀)
  iexact Ha

theorem etcdUserGrantRoleSpecV_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (md : GrpcMd) (ur : GoString × GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Ψe : GoString → IProp GF) (hl : ur.1.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.cl P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserGrantRole ur.1 ur.2) Q ⊢
      etcdUserGrantRoleSpecV Γ md ur
        (fun _ => adminPostD eps Γ γR P (irrUserGrantRole ur.1 ur.2) Q) Ψe := by
  unfold etcdUserGrantRoleSpecV
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  isplitr
  · ipureintro; exact hl
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_D eps Γ γR hr P om ho _ _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

theorem etcdRoleAddSpecV_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (md : GrpcMd) (name : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Ψe : GoString → IProp GF) (hl : name.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.cl P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleAdd name) Q ⊢
      etcdRoleAddSpecV Γ md name (fun _ => adminPostD eps Γ γR P (irrRoleAdd name) Q) Ψe := by
  unfold etcdRoleAddSpecV
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  isplitr
  · ipureintro; exact hl
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_D eps Γ γR hr P om ho _ _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

theorem etcdRoleGrantPermissionSpecV_D [NetProtoGS] (eps : List GoString) (Γ : DistView)
    (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString)
    (om : GrpcMd) (ho : outTokOk P om) (md : GrpcMd) (nw : GoString × auth.PermW)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) (hl : nw.1.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.cl P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝))
          (irrRoleGrantPermission nw.1 (some nw.2)) Q ⊢
      etcdRoleGrantPermissionSpecV Γ md nw
        (fun _ => adminPostD eps Γ γR P (irrRoleGrantPermission nw.1 (some nw.2)) Q) Ψe := by
  unfold etcdRoleGrantPermissionSpecV
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  isplitr
  · ipureintro; exact hl
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_D eps Γ γR hr P om ho _ _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

theorem etcdAuthEnableSpecV_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (md : GrpcMd) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.cl P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) irrAuthEnable Q ⊢
      etcdAuthEnableSpecV Γ md () (fun _ => adminPostD eps Γ γR P irrAuthEnable Q) Ψe := by
  unfold etcdAuthEnableSpecV
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_D eps Γ γR hr P om ho _ _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

end entries

end authon
end etcd_dist
end EtcdGrove
end Perennial
