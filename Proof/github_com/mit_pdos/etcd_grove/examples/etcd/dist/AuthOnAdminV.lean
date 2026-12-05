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
  `R1At` (R1 restated, a member fact owed by M1/M2) and `srvRaftLogInv`. AO3 discharges the update in the
  continuation through the run's post.
- `…_D` (client): the `authd` axiom's premises (its `histAu` at `userOk P`, `outTokOk P om`, `γR.raft.log =
  Γ.kv.rlog`) and an attempt's token fact (`tokAttV`, from `attemptTokOk_elim` at C1's `userTokAt`) give the
  entry's precondition, with the continuation that turns the entry's reply, at the member that served it, into
  the axiom's post (`adminRepliedD`). The user `u` the client's tokens are bound to must be one `P` may be
  bound to (`hu : userOk P u`; see `AuthOnView`'s header).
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

/-- **The auth-on `Auth/UserAdd` entry of `Γ`** (`v3rpc.etcdUserAddSpecW` at the view). -/
def etcdUserAddSpecV (Γ : DistView) :
    GrpcMd → UserAddW → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (m : UserAddW) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : List auth.AuthState → IProp GF, ⌜m.name.length ≤ backend.maxKeySize⌝ ∗
      □ (∀ um : apply.UserAddModel, ⌜um.name = m.name ∧ um.noPassword = false ∧ um.pwSure⌝ →
        histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) (irrUserAdd um) Q) ∗
      (userAddRepliedV Γ.kv.rlog Γ.kv (auth.mdTokenOf md) m.name Q -∗ Φ ()))

/-- **The auth-on `Auth/UserGrantRole` entry of `Γ`** (`v3rpc.etcdUserGrantRoleSpecW` at the view). -/
def etcdUserGrantRoleSpecV (Γ : DistView) :
    GrpcMd → GoString × GoString → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (ur : GoString × GoString) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : List auth.AuthState → IProp GF, ⌜ur.1.length ≤ backend.maxKeySize⌝ ∗
      histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) (irrUserGrantRole ur.1 ur.2) Q ∗
      (adminRepliedV Γ.kv.rlog Γ.kv (auth.mdTokenOf md) (irrUserGrantRole ur.1 ur.2) Q -∗ Φ ()))

/-- **The auth-on `Auth/RoleAdd` entry of `Γ`** (`v3rpc.etcdRoleAddSpecW` at the view). -/
def etcdRoleAddSpecV (Γ : DistView) :
    GrpcMd → GoString → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (name : GoString) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : List auth.AuthState → IProp GF, ⌜name.length ≤ backend.maxKeySize⌝ ∗
      histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) (irrRoleAdd name) Q ∗
      (adminRepliedV Γ.kv.rlog Γ.kv (auth.mdTokenOf md) (irrRoleAdd name) Q -∗ Φ ()))

/-- **The auth-on `Auth/RoleGrantPermission` entry of `Γ`** (`v3rpc.etcdRoleGrantPermissionSpecW` at the
view). -/
def etcdRoleGrantPermissionSpecV (Γ : DistView) :
    GrpcMd → GoString × auth.PermW → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (nw : GoString × auth.PermW) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : List auth.AuthState → IProp GF, ⌜nw.1.length ≤ backend.maxKeySize⌝ ∗
      histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md))
        (irrRoleGrantPermission nw.1 (some nw.2)) Q ∗
      (adminRepliedV Γ.kv.rlog Γ.kv (auth.mdTokenOf md) (irrRoleGrantPermission nw.1 (some nw.2)) Q -∗
        Φ ()))

/-- **The auth-on `Auth/AuthEnable` entry of `Γ`** (`v3rpc.etcdAuthEnableSpecW` at the view). -/
def etcdAuthEnableSpecV (Γ : DistView) :
    GrpcMd → Unit → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (_ : Unit) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : List auth.AuthState → IProp GF,
      histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) irrAuthEnable Q ∗
      (adminRepliedV Γ.kv.rlog Γ.kv (auth.mdTokenOf md) irrAuthEnable Q -∗ Φ ()))

/-! ## Server side: a caller of an entry meets the member's spec -/

/-- The member facts the server side takes (persistent). -/
abbrev memberAdmV (T : IProp GF) (ρ : ReqNames) (Γ : DistView) (mid : w64) : IProp GF :=
  iprop(□ (T -∗ False) ∗ R1At (Γ.au mid) Γ.kv.rlog ∗ srvRaftLogInv ρ.raft)

/-- The continuation: the entry's, told the view's reply, is the member's under an update. -/
theorem adminCont_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (Φ : Unit → IProp GF) :
    memberAdmV T ρ Γ mid ∗ (adminRepliedV Γ.kv.rlog Γ.kv tok rq Q -∗ Φ ()) ⊢
      (v3rpc.adminReplied T E ρ tok rq Q -∗ |={⊤}=> Φ ()) := by
  iintro ⟨⟨#HT, #HR, #Hinv⟩, Hk⟩ Hr
  imod (adminReplied_V T E ρ (Γ.au mid) Γ.kv hM hk hh hr hc tok rq Q) $$ [Hr] with Hr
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
  iintro ⟨⟨#HT, #HR, #Hinv⟩, #HΨe, %Q, %Hl, #Hau, Hk⟩
  isplitr
  · iexact HΨe
  iexists Q
  isplitr
  · ipureintro; exact Hl
  isplitr
  · iintro !> %um %hum
    iapply (authHistAuT_of_V T E ρ (Γ.au mid) Γ.kv hM hk hh hr)
    isplitl []
    · iframe HT HR
    iapply Hau; ipureintro; exact hum
  iintro Hr
  iunfold v3rpc.userAddReplied at Hr
  icases Hr with ⟨%um, %hum, #Hr⟩
  imod (adminReplied_V T E ρ (Γ.au mid) Γ.kv hM hk hh hr hc _ _ Q) $$ [Hr] with #Hr
  · iframe HT HR Hinv Hr
  imodintro
  iapply Hk
  unfold userAddRepliedV
  iexists um
  iframe Hr
  ipureintro; exact hum

/-- The four admin entries of one request: their member→entry step. -/
theorem adminSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (Φ : Unit → IProp GF) :
    memberAdmV T ρ Γ mid ∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.kv.rlog tok) rq Q ∗
        (adminRepliedV Γ.kv.rlog Γ.kv tok rq Q -∗ Φ ()) ⊢
      v3rpc.authHistAuT T E ρ tok rq Q ∗ (v3rpc.adminReplied T E ρ tok rq Q -∗ |={⊤}=> Φ ()) := by
  iintro ⟨⟨#HT, #HR, #Hinv⟩, #Hau, Hk⟩
  isplitr [Hk]
  · iapply (authHistAuT_of_V T E ρ (Γ.au mid) Γ.kv hM hk hh hr)
    isplitl []
    · iframe HT HR
    iexact Hau
  iapply (adminCont_M T E ρ Γ mid hM hk hh hr hc tok rq Q Φ)
  isplitl []
  · isplitl []
    · imodintro; iexact HT
    isplitl []
    · iexact HR
    iexact Hinv
  iexact Hk

theorem etcdUserGrantRoleSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md ur Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdUserGrantRoleSpecV Γ md ur Φ Ψe ⊢
      v3rpc.etcdUserGrantRoleSpecW T E ρ md ur (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md ur Φ Ψe
  unfold etcdUserGrantRoleSpecV v3rpc.etcdUserGrantRoleSpecW
  iintro ⟨#HM, #HΨe, %Q, %Hl, H⟩
  isplitr
  · iexact HΨe
  iexists Q
  isplitr
  · ipureintro; exact Hl
  iapply (adminSpecV_M T E ρ Γ mid hM hk hh hr hc _ _ Q Φ)
  iframe HM H

theorem etcdRoleAddSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md name Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdRoleAddSpecV Γ md name Φ Ψe ⊢
      v3rpc.etcdRoleAddSpecW T E ρ md name (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md name Φ Ψe
  unfold etcdRoleAddSpecV v3rpc.etcdRoleAddSpecW
  iintro ⟨#HM, #HΨe, %Q, %Hl, H⟩
  isplitr
  · iexact HΨe
  iexists Q
  isplitr
  · ipureintro; exact Hl
  iapply (adminSpecV_M T E ρ Γ mid hM hk hh hr hc _ _ Q Φ)
  iframe HM H

theorem etcdRoleGrantPermissionSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md nw Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdRoleGrantPermissionSpecV Γ md nw Φ Ψe ⊢
      v3rpc.etcdRoleGrantPermissionSpecW T E ρ md nw (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md nw Φ Ψe
  unfold etcdRoleGrantPermissionSpecV v3rpc.etcdRoleGrantPermissionSpecW
  iintro ⟨#HM, #HΨe, %Q, %Hl, H⟩
  isplitr
  · iexact HΨe
  iexists Q
  isplitr
  · ipureintro; exact Hl
  iapply (adminSpecV_M T E ρ Γ mid hM hk hh hr hc _ _ Q Φ)
  iframe HM H

theorem etcdAuthEnableSpecV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    ∀ md x Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdAuthEnableSpecV Γ md x Φ Ψe ⊢
      v3rpc.etcdAuthEnableSpecW T E ρ md x (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md x Φ Ψe
  unfold etcdAuthEnableSpecV v3rpc.etcdAuthEnableSpecW
  iintro ⟨#HM, #HΨe, %Q, H⟩
  isplitr
  · iexact HΨe
  iexists Q
  iapply (adminSpecV_M T E ρ Γ mid hM hk hh hr hc _ _ Q Φ)
  iframe HM H

/-! ## Client side: an `authd` axiom's premises give the entry's precondition, its reply the axiom's post -/

/-- **The `authd` admin post at any member that served the call** (what the client's continuation is told:
the member comes from the run, `servedBy`). -/
def adminPostD [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(∀ mid : w64, servedBy eps Γ mid -∗ adminRepliedD eps Γ γR P rq Q)

/-- The client's continuation: the view's reply gives the `authd` post at the member that served it. -/
theorem adminCont_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (u : GoString) (hu : userOk P u) (om : GrpcMd)
    (ho : outTokOk P om) (tok : Option GoString) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    tokAttV Γ.kv.rlog u om tok ⊢
      (adminRepliedV Γ.kv.rlog Γ.kv tok rq Q -∗ adminPostD eps Γ γR P rq Q) := by
  unfold adminPostD
  iintro #Ha #Hr %mid Hs
  iapply (adminRepliedD_of_V eps Γ γR hr P u hu om ho mid tok rq Q)
  iframe Hs Ha Hr

theorem etcdUserAddSpecV_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (u : GoString) (hu : userOk P u) (om : GrpcMd)
    (ho : outTokOk P om) (md : GrpcMd) (m : UserAddW) (Q : List auth.AuthState → IProp GF)
    (Ψe : GoString → IProp GF) (hl : m.name.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.kv.rlog u om (auth.mdTokenOf md) ∗
        □ (∀ um : apply.UserAddModel, ⌜um.name = m.name ∧ um.noPassword = false⌝ →
          histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserAdd um) Q) ⊢
      etcdUserAddSpecV Γ md m
        (fun _ => iprop(∀ mid : w64, servedBy eps Γ mid -∗ ∃ um : apply.UserAddModel,
          ⌜um.name = m.name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
          adminRepliedD eps Γ γR P (irrUserAdd um) Q)) Ψe := by
  unfold etcdUserAddSpecV
  iintro ⟨#HΨe, #Ha, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q
  isplitr
  · ipureintro; exact hl
  isplitr
  · iintro !> %um %hum
    iapply (histAuV_of_D γR Γ.kv hr P u hu om ho _ _ Q)
    iframe Ha
    iapply Hau; ipureintro; exact ⟨hum.1, hum.2.1⟩
  iintro #Hr %mid Hs
  iapply (userAddRepliedD_of_V eps Γ γR hr P u hu om ho mid _ m.name Q)
  iframe Hs Ha Hr

/-- The four admin entries of one request: their client step. -/
theorem adminSpecV_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (u : GoString) (hu : userOk P u) (om : GrpcMd)
    (ho : outTokOk P om) (tok : Option GoString) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    tokAttV Γ.kv.rlog u om tok ∗ histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ⊢
      histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.kv.rlog tok) rq Q ∗
        (adminRepliedV Γ.kv.rlog Γ.kv tok rq Q -∗ adminPostD eps Γ γR P rq Q) := by
  iintro ⟨#Ha, #Hau⟩
  isplitl []
  · iapply (histAuV_of_D γR Γ.kv hr P u hu om ho tok rq Q)
    iframe Ha Hau
  iapply (adminCont_D eps Γ γR hr P u hu om ho tok rq Q)
  iexact Ha

theorem etcdUserGrantRoleSpecV_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (u : GoString) (hu : userOk P u) (om : GrpcMd)
    (ho : outTokOk P om) (md : GrpcMd) (ur : GoString × GoString) (Q : List auth.AuthState → IProp GF)
    (Ψe : GoString → IProp GF) (hl : ur.1.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.kv.rlog u om (auth.mdTokenOf md) ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserGrantRole ur.1 ur.2) Q ⊢
      etcdUserGrantRoleSpecV Γ md ur
        (fun _ => adminPostD eps Γ γR P (irrUserGrantRole ur.1 ur.2) Q) Ψe := by
  unfold etcdUserGrantRoleSpecV
  iintro ⟨#HΨe, #Ha, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q
  isplitr
  · ipureintro; exact hl
  iapply (adminSpecV_D eps Γ γR hr P u hu om ho _ _ Q)
  iframe Ha Hau

theorem etcdRoleAddSpecV_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (u : GoString) (hu : userOk P u) (om : GrpcMd)
    (ho : outTokOk P om) (md : GrpcMd) (name : GoString) (Q : List auth.AuthState → IProp GF)
    (Ψe : GoString → IProp GF) (hl : name.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.kv.rlog u om (auth.mdTokenOf md) ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleAdd name) Q ⊢
      etcdRoleAddSpecV Γ md name (fun _ => adminPostD eps Γ γR P (irrRoleAdd name) Q) Ψe := by
  unfold etcdRoleAddSpecV
  iintro ⟨#HΨe, #Ha, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q
  isplitr
  · ipureintro; exact hl
  iapply (adminSpecV_D eps Γ γR hr P u hu om ho _ _ Q)
  iframe Ha Hau

theorem etcdRoleGrantPermissionSpecV_D [NetProtoGS] (eps : List GoString) (Γ : DistView)
    (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (u : GoString)
    (hu : userOk P u) (om : GrpcMd) (ho : outTokOk P om) (md : GrpcMd) (nw : GoString × auth.PermW)
    (Q : List auth.AuthState → IProp GF) (Ψe : GoString → IProp GF) (hl : nw.1.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.kv.rlog u om (auth.mdTokenOf md) ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝))
          (irrRoleGrantPermission nw.1 (some nw.2)) Q ⊢
      etcdRoleGrantPermissionSpecV Γ md nw
        (fun _ => adminPostD eps Γ γR P (irrRoleGrantPermission nw.1 (some nw.2)) Q) Ψe := by
  unfold etcdRoleGrantPermissionSpecV
  iintro ⟨#HΨe, #Ha, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q
  isplitr
  · ipureintro; exact hl
  iapply (adminSpecV_D eps Γ γR hr P u hu om ho _ _ Q)
  iframe Ha Hau

theorem etcdAuthEnableSpecV_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (u : GoString) (hu : userOk P u) (om : GrpcMd)
    (ho : outTokOk P om) (md : GrpcMd) (Q : List auth.AuthState → IProp GF) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.kv.rlog u om (auth.mdTokenOf md) ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) irrAuthEnable Q ⊢
      etcdAuthEnableSpecV Γ md () (fun _ => adminPostD eps Γ γR P irrAuthEnable Q) Ψe := by
  unfold etcdAuthEnableSpecV
  iintro ⟨#HΨe, #Ha, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q
  iapply (adminSpecV_D eps Γ γR hr P u hu om ho _ _ Q)
  iframe Ha Hau

end entries

end authon
end etcd_dist
end EtcdGrove
end Perennial
