/-
**The server's mode variants of its merged specs** (the auth-mode merge,
`notes/auth-mode-merge-plan.md`, 2026-10-29): a merged spec is one statement for both auth modes,
the mode the environment's (`E.authOn`); for each, until its callers are merged too, the
statements of the two modes as they were (`specOff`, with the premise `E.authOn = false`, and
`specOn`, with `E.authOn = true`) and their corollaries `spec_off`/`spec_on` (no second proof:
`.claude/skills/spec/PRINCIPLES.md`, "One spec per function"). Each goes when no caller uses it.

The request path (step 5, 2026-10-29): `parseProposeCtxErr`, `processInternalRaftRequestOnce`,
`raftRequest`, `doSerialize`. (Their instances at a mode, `<F>.specM on`, went in the auth
component's stage 3, 2026-11-04: a caller applies `<F>.spec` and reads `E.authOn` off the
proposer's view, `isServerReqM_authOn`.) Their `<F>.specOff`, the mode-off statement before the
merge (`<F>.spec_off`), went with the auth-off servers (no-mode N3 m5a, 2026-12-06), as did
`applyEntryNormal.specOff`: every server runs at `.on γa`. The off and on texts of
`Put`, `DeleteRange`, `Range` and `Txn` themselves went in the auth component's stage 4
(2026-11-04): their clients take the merged spec at `E.authOn`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__snapshotIfNeededAndCompactRaftLog
public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__parseProposeCtxErr
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__processInternalRaftRequestOnce
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__doSerialize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Put
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__DeleteRange
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Range
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyEntryNormal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SDRun
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AppliedIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__run
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__start
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Start
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AuthEnable
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__UserAdd
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RoleAdd
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__UserGrantRole
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RoleGrantPermission
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AuthDisable
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__UserDelete
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__UserChangePassword
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__UserRevokeRole
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RoleRevokePermission
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RoleDelete

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section variants
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-! ## `applyEntryNormal` -/

/-- **`spec` in the auth mode `on`** (a corollary, `spec_on`) (the auth plan's E3o, 2026-10-27; `notes/decisions.md`, "E3o of
the auth plan"): the server as the apply thread sees it with auth on (`isServerM`: the wait's
results `resultΨOn`, the applied logs the mode-`on` model's, `srvKVInvs`), the environment's
mode `on γa`; the applier state with the auth row at the model's auth state `sa`
(`srvApplyKVOn`), the apply thread at the mode-`on` model of `A` (`kvAppliedOn`, from the server's
start state `srvAuthSt0`); the entry's premise `entryOkOn` (an admitted admin request too) (auth-lease S3c: until then also the
server's lessor finding no lease, `srvLessorNil`); one time
receipt (an admin step's cost, E2l) under the receipts' bound. After the entry, as `spec`'s, the
apply thread at the model's state after `A ++ [m]` (its auth state `sa'`), the log deposited as the
mode-`on` model's (`srvAppliedPre`, `kvLogAtM`), and a registered proposer's result handed
over with the auth layer's verdict the model's (`resultΨOn`). -/
abbrev EtcdServer.applyEntryNormal.specOn
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl) : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (b : GoInterface) (e : Loc) (m : EntryModel) (st : ApplyState) (v3 : Bool) (x : apply.ApplyKV)
    (γr : ReadNames) (k0 : Nat) (ot : Option GName) (v : w64) (A : List EntryModel) (γa : auth.AuthNames)
    (sa : auth.AuthState) (A₀ : List EntryModel) (r : apply.RestM) (rt : w64),
  E.authMode = .on γa → rt ≠ W64 0 → srvBeTie E b →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ciRaftTerm γ.ci rt ∗
      □ ciTripAt (Tripc γr.raft.raft.cl) γr.raft.raft.cl rt m.index ∗
      (if v3 then iprop(
        isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) ∗ entryWaitOk ρ E m ∗
        entryRegd ρ.wait ρ.ids m ot ∗ entryAt e m ∗ applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗
        srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvApplyKVOn s E ρ.wait γ ρ.lw x sa (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗ srvWT E ∗ srvFS s ∗
        ⧗ 1 ∗ apply.adminWTs E ∗ srvAppliedOwn γr v ∗ appliedLogAt γr v x.log ∗ committedAtLeast γr m.index ∗
        kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ∗ srvRestM E γr k0 A ∗
        ⌜srvMemCover γr.raft γr.kv.c0 k0 A⌝ ∗ srvRLogLb γr.raft (A ++ [m]) ∗
        ⌜uint.Z v = uint.Z γr.raft.ai0 + A.length ∧ uint.Z γr.kv.c0 < uint.Z m.index⌝ ∗
        ⌜uint.Z m.index = uint.Z v + 1⌝ ∗
        ⌜st.pending = false ∧ entryOkOn E.lm x m ∧ m.typ = W32 0 ∧ receiptBound GF ≤ 2 ^ 48⌝ ∗
        (ciApplying ci m.index m.term ∗
          ⌜m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
            uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
          ⌜uint.Z (ciEff γ st.k) + 1 = uint.Z m.index ∧ 1 ≤ uint.Z (ciEff γ st.k)⌝) ∗
        -- (C1's A1, 2026-10-28) the rights to issue tokens at the consistent index
        srvTokRights γr.raft E (ciEff γ st.k))
      else iprop(
        isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) ∗ entryWaitOk ρ E m ∗ entryAt e m ∗ applyThreadOpt γ qo st ∗
        applyBackend γ ci b ∗ srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvApplyKVOn s E ρ.wait γ ρ.lw x sa (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗
        srvWT E ∗ srvFS s ∗ ⧗ 1 ∗ apply.adminWTs E ∗ committedAtLeast γr m.index ∗ srvRestRpM E γr A₀ r ∗
        srvRLogLb γr.raft A₀ ∗ ⌜m ∈ A₀⌝ ∗
        ⌜st.pending = false ∧ entryOkOn E.lm x m ∧ m.typ = W32 0 ∧
          uint.Z m.index ≤ uint.Z (ciEff γ st.k) ∧ receiptBound GF ≤ 2 ^ 48 ∧ x.chain = γr.kv.ch0 ∧
          -- (#102 item 11, 2026-12-22) a version request replayed: the backend, ahead of it, holds a cluster version
          (∀ k, k ∈ γr.raft.raft.cfg → (r.mem !! k).isSome = true) ∧ clusterVerReplay m r⌝)) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyEntryNormal"))
      (Val #e)) (Val #v3))
  {{ RET #(); applyBackend γ ci b ∗ ciRaftTerm γ.ci rt ∗ srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvFS s ∗
      (if v3 then iprop(
        (∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (sa' : auth.AuthState),
          srvApplyKVOn s E ρ.wait γ ρ.lw x' sa' (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗ ⌜entryStep (srvClaimM γr A) m true x x' out⌝ ∗
          entryDelivered ρ.wait m ot out ∗ srvAppliedPre γr v m.index x'.log ∗
          kvAppliedOn γr.raft γr.kv (A ++ [m]) x' sa' (kvLeases γr.kv (A ++ [m])) ∗ srvRestM E γr k0 (A ++ [m])) ∗
        (ciApplying ci m.index m.term ∗
          ∃ eff : w64, applyThreadOpt γ qo ⟨m.index, m.index, eff, false⟩) ∗
        srvTokRights γr.raft E m.index)
      else iprop(
        (∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), srvApplyKVOn s E ρ.wait γ ρ.lw x' sa (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗
          ⌜entryStep (W64 0) m false x x' out⌝) ∗
        srvRestRpM E γr A₀ (restEntryV2 m r) ∗ applyThreadOpt γ qo st)) }}

/-- **`specOn`**, `spec` in the mode `on` (the auth-mode merge's corollary). -/
theorem EtcdServer.applyEntryNormal.spec_on
    {qo : Option Qp}
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF} {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMsc : Cluster → TMFam GF} {TMsch : Cluster → ApplyNames → TMFam GF}
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (h : EtcdServer.applyEntryNormal.spec (GF := GF) (hG := hG) qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch)) :
    EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) (qo := qo) (CIPc := CIPc) (Tripc := Tripc) (HkS := HkS) (TMsc := TMsc) (TMsch := TMsch) := by
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt
  have hon : E.authOn = true := by rw [apply.AEnv.authOn_eq, hM]; rfl
  have := h s γ ci TM E ρ b e m st v3 x γr k0 ot v A sa A₀ r rt (by rw [hM]; simp) hrt hbt
  rw [hon] at this
  cases v3
  · simp only [srvApplyKVM_true, entryOkM_true, Bool.false_eq_true, ↓reduceIte] at this ⊢
    iintro %Φ ⟨#Hpkg, Hrt, #Hsup, #Hsrv, #Hew, He, Hst, Hbe, Hlr, Hgr, Hmr, HKV, Hwt, Hfs, Hr, Hawt, #Hcm, HRS, #HA0,
      %HmA, %Hpo⟩ HΦ
    iapply this $$ [Hrt He Hst Hbe Hlr Hgr Hmr HKV Hwt Hfs Hr Hawt HRS] HΦ
    iframe Hpkg Hrt Hsup Hsrv Hew He Hst Hbe Hlr Hgr Hmr HKV Hwt Hfs Hr Hawt Hcm HRS HA0
    isplitr; · ipureintro; exact fun _ => Hpo.2.2.2.2.1
    ipureintro
    exact ⟨HmA, Hpo.1, Hpo.2.1, Hpo.2.2.1, Hpo.2.2.2.1,
      fun _ => Hpo.2.2.2.2.2.1, Hpo.2.2.2.2.2.2⟩
  · simp only [srvApplyKVM_true, kvAppliedM_true, entryOkM_true,
      ↓reduceIte] at this ⊢
    iintro %Φ ⟨#Hpkg, Hrt, #Hsup, #Hsrv, #Hew, Hrg, He, Hst, Hbe, Hlr, Hgr, Hmr, HKV, Hwt, Hfs, Hr, Hawt, Hao, Hlog,
      #Hcm, Hka, HRS, %Hmc, #Hrl, %Hv, %Hidx, %Hpre, Hv3, Htok⟩ HΦ
    iapply this $$ [Hrt Hrg He Hst Hbe Hlr Hgr Hmr HKV Hwt Hfs Hr Hawt Hao Hlog Hka HRS Hv3 Htok] HΦ
    iframe Hpkg Hrt Hsup Hsrv Hew Hrg He Hst Hbe Hlr Hgr Hmr HKV Hwt Hfs Hr Hawt Hao Hlog Hcm Hka HRS Hrl Hv3 Htok
    isplitr; · ipureintro; exact fun _ => Hpre.2.2.2
    ipureintro; exact ⟨Hmc, Hv, Hidx, Hpre.1, Hpre.2.1, Hpre.2.2.1⟩

end variants

/-! ## The apply loop (`apply`'s and `applyEntries`' mode corollaries went with R2d'a swap batch 3: their proofs prove `specAt`/`specBatchAt` at the mode) -/

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

open Iris.ProofMode

/-- **The start's consistent index at most raft's first index** (R2d'a, Q23 (a), 2026-11-06): the
KV invariant's `c0 ≤ ai0` (`kvInv`; no-mode N3 m5a: until then in either mode, `kvInvOff` too). So every entry after the applied
index is above `c0`: `applyEntryNormal.spec`'s `v3` case is the only one `apply` reaches. -/
theorem isServerM_c0_le (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    ⊢ isServerM s γ ci TM E ρ γr ={⊤}=∗ ⌜uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0⌝ := by
  iintro #Hsrv
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨-, -, -, -, #Hat, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, #Hkvi⟩
  ihave #Hkvi : srvKVInvs E γr $$ []
  · iapply srvKVInvsM_true; iexact Hkvi
  iunfold srvKVInvs at Hkvi
  icases Hkvi with ⟨#HkI, -⟩
  iunfold kvInv at HkI
  icases HkI with ⟨#HkI, -⟩
  have HkvM := kvMainN_sub_of (E := ⊤) (fun _ _ => CoPset.mem_full)
  iinv HkI with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro; ipureintro; exact Hok.2.2.2.1

end loop

section merged
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-! ### The auth component's merged specs' off and on texts (stage 2, 2026-11-04)

Until stage 2 these were the linked specs (`X.spec`, `X.specOn`); the merged `X.spec` (one
statement over `C : AuthC`) is now linked, and these, with their texts unchanged, are its
corollaries (`X.spec_off`, `X.spec_on`), what the off-only examples and the `_on` results took.
Stage 3 (2026-11-04) deleted them: their callers instantiate the merged specs. What is left here is
a lemma about the merged `applyAll`'s matcher (no-mode N3 m5a, 2026-12-06: the off premise's laws,
`isServerBuilt_off`/`isServerBuilt_offC`, went with the auth-off servers). -/

/-- The merged `applyAll.specBatch`'s running-token match is `srvRunH` (the auth component's 2c). -/
theorem srvRunH_applyAll_specBatch (γs : ServerRaftNames) (dv : Option NodeH) :
    _root_.Perennial.EtcdGrove.EtcdServer.applyAll.specBatch.match_1 (fun _ => IProp GF) dv
      (fun _ => iprop(True))
      (fun n => letI := srvStor (GF := GF) γs.raft; nodeRunning n γs.raft.cl srvClusterN (1 : Qp).half) =
      srvRunH γs dv := by
  cases dv <;> rfl

end merged

/-! ## The admin proposers with auth on (the mode-cleanup stage, 2026-11-15)

`AuthEnable`, `UserAdd`, `RoleAdd`, `UserGrantRole`, `RoleGrantPermission`: each function's one spec is
the mode-free `spec` (the contract `authRaftOk` passed through); `specOn` is its instance at
`raftRequest.spec` with auth on (`authRaftOk_on`), a corollary (`spec_on`; until 2026-11-15 the
functions' `wp_proofOn`, in their proof files). No mode-indexed form: with auth off an admin request is
outside the KV model (`reqPropOk` admits KV requests only). -/

section admin
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSimpArgs false

/-- **`s.AuthEnable(ctx, r)` with auth on** (the auth plan's E3w, 2026-10-27; `AdminOn.lean`): `spec`
with its contract `raftRequest.spec` with auth on's (`authRaftOk_on`), the request admitted (`adminPropOk`);
the outcome `authEntryOut` of `adminOutOn`: on success, the request applied at the committed prefix
`L` before its entry (`appliedOkM true`), the auth state after it published (`pubAfterM true`) and
its step determinate there (`adminQh`), with (5b) the result `Q` of its client's update of the
auth history (`histAu`) if its entry is recorded; else the apply thread's error, or the request
perhaps proposed. (kvscw-r1d) The request's `unknownFields` read-only, as `spec`'s. -/
abbrev EtcdServer.AuthEnable.specOn : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF))
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜r ≠ null⌝ ∗
      apply.ufRoIs etcdserverpb.AuthEnableRequest r ∗
      adminPreOn s E ρ ctx tok cd F
        (adminHistAu s E ρ tok irrAuthEnable Q L₀) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"AuthEnable"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗
      authEntryOut (adminOutOn s E ρ tok irrAuthEnable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthEnable Q L₀)
        (adminHistAu s E ρ tok irrAuthEnable Q L₀)
        etcdserverpb.AuthEnableResponse.ty) resp err }}

/-- `spec`'s instance at `raftRequest.spec` with auth on (`authRaftOk_on`). -/
theorem EtcdServer.AuthEnable.spec_on
    (h : EtcdServer.AuthEnable.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.AuthEnable.specOn (GF := GF) (hG := hG) := by
  intro s E ρ ctx tok cd Qa L₀ r F
  let Hh := adminHistAu (GF := GF) s E ρ tok irrAuthEnable Qa L₀
  wp_start_folded as ⟨%Hr, #Hruf, HP⟩
  ihave #Hc : authRaftOk s ctx irrAuthEnable etcdserverpb.AuthEnableResponse.ty (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok irrAuthEnable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthEnable Qa L₀)
        (adminHistAu s E ρ tok irrAuthEnable Qa L₀) etcdserverpb.AuthEnableResponse.ty) $$ []
  · iapply authRaftOk_on hRR s E ρ ctx tok cd irrAuthEnable F _ _ Qa L₀ _ rfl rfl adminPropOk_authEnable
      rfl (adminHistAu_restore _ _ _ _ _ _ _) (fun _ _ => .rfl)
  wp_apply h s ctx r (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok irrAuthEnable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthEnable Qa L₀)
        (adminHistAu s E ρ tok irrAuthEnable Qa L₀) etcdserverpb.AuthEnableResponse.ty) $$ [HP] as %resp %err H
  · iframe # HP
    ipureintro; exact Hr
  iapply HΦ
  iexact H

/-- **`s.UserAdd(ctx, r)` with auth on** (the auth plan's E3w, 2026-10-27; `AdminOn.lean`): `spec`
with its contract `raftRequest.spec` with auth on's (`authRaftOk_on`), the request admitted (`adminPropOk`,
for a name of at most `maxKeySize` bytes, its password choice sure by `spec`); the outcome: the
hashing's error before any proposal (`applyErrIs`, `adminPreOn` back), or `authEntryOut` of `userAddOutOn`: on
success, the request applied at the committed prefix `L` before its entry (`appliedOkM true`), the
auth state after it published (`pubAfterM true`) and its step determinate there (`adminQh`), with
(5b) the result `Q` of its client's update of the auth history (`userAddHistAu`) if its entry is
recorded; else the apply thread's error, or the request perhaps proposed. -/
abbrev EtcdServer.UserAdd.specOn : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF)) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (ast : GoInterfaceOk)
    (r : Loc) (name pw hpw : GoString) (o : Loc) (b : Bool) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef EtcdServer go!"authStore" s ↦□ GoInterface.ok ast ∗
      bcryptCostOk ast ∗
      ⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserAddRequest go!"Name" r ↦□ name ∗
      apply.ufRoIs etcdserverpb.AuthUserAddRequest r ∗
      structFieldRef etcdserverpb.AuthUserAddRequest go!"Password" r ↦ pw ∗
      structFieldRef etcdserverpb.AuthUserAddRequest go!"HashedPassword" r ↦ hpw ∗
      structFieldRef etcdserverpb.AuthUserAddRequest go!"Options" r ↦□ o ∗ auth.userOptsAt o b ∗
      ⌜name.length ≤ backend.maxKeySize⌝ ∗
      adminPreOn s E ρ ctx tok cd F (userAddHistAu s E ρ tok name b Q L₀) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"UserAdd"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
        adminPreOn s E ρ ctx tok cd F (userAddHistAu s E ρ tok name b Q L₀)) ∨
      (applyErrIs err ∗ authEntryOut (userAddOutOn s E ρ tok F name b Q L₀) resp err) }}

/-- `spec`'s instance at `raftRequest.spec` with auth on (`authRaftOk_on`, for every model of the
request). -/
theorem EtcdServer.UserAdd.spec_on
    (h : EtcdServer.UserAdd.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.UserAdd.specOn (GF := GF) (hG := hG) := by
  intro s E ρ ctx tok cd Qa L₀ ast r name pw hpw o b F
  wp_start_folded as ⟨#Hast, #Hcost, %Hrnn, #HN, #Hruf, Hpw, Hhpw, #Ho, #Hopts, %Hn, HP⟩
  ihave #Hc : □ (∀ m : apply.UserAddModel, ⌜m.name = name ∧ m.noPassword = b ∧ m.pwSure⌝ →
      authRaftOk s ctx (irrUserAdd m) etcdserverpb.AuthUserAddResponse.ty
        (adminPreOn s E ρ ctx tok cd F (userAddHistAu s E ρ tok name b Qa L₀))
        (userAddOutOn s E ρ tok F name b Qa L₀)) $$ []
  · imodintro
    iintro %m %Hm
    obtain ⟨Hmn, Hmb, Hms⟩ := Hm
    iapply authRaftOk_on hRR s E ρ ctx tok cd (irrUserAdd m) F _ _ Qa L₀ _ rfl rfl
      (adminPropOk_userAdd m (Hmn ▸ Hn) Hms) rfl
      (by
        unfold userAddHistAu
        exact adminHistAuF_restore s E ρ tok
          (fun m : apply.UserAddModel => m.name = name ∧ m.noPassword = b ∧ m.pwSure) irrUserAdd Qa L₀ m ⟨Hmn, Hmb, Hms⟩)
    iintro %l %err H
    iunfold userAddOutOn
    iexists m
    iframe H
    ipureintro; exact ⟨Hmn, Hmb, Hms⟩
  wp_apply h s ctx ast r name pw hpw o b
      (adminPreOn s E ρ ctx tok cd F (userAddHistAu s E ρ tok name b Qa L₀))
      (userAddOutOn s E ρ tok F name b Qa L₀) $$ [Hpw Hhpw HP] as %resp %err H
  · iframe # Hpw Hhpw HP
    ipureintro; exact Hrnn
  iapply HΦ
  iexact H

/-- **`s.RoleAdd(ctx, r)` with auth on** (the auth plan's E3w, 2026-10-27; `AdminOn.lean`): `spec`
with its contract `raftRequest.spec` with auth on's (`authRaftOk_on`), the request admitted (`adminPropOk`, for a name of at most `maxKeySize` bytes);
the outcome `authEntryOut` of `adminOutOn`: on success, the request applied at the committed prefix
`L` before its entry (`appliedOkM true`), the auth state after it published (`pubAfterM true`) and
its step determinate there (`adminQh`), with (5b) the result `Q` of its client's update of the
auth history (`histAu`) if its entry is recorded; else the apply thread's error, or the request
perhaps proposed. -/
abbrev EtcdServer.RoleAdd.specOn : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF))
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (name : GoString) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ apply.authRoleAddIs r name ∗
      apply.ufRoIs etcdserverpb.AuthRoleAddRequest r ∗ ⌜name.length ≤ backend.maxKeySize⌝ ∗
      adminPreOn s E ρ ctx tok cd F
        (adminHistAu s E ρ tok (irrRoleAdd name) Q L₀) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"RoleAdd"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗
      authEntryOut (adminOutOn s E ρ tok (irrRoleAdd name) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleAdd name) Q L₀)
        (adminHistAu s E ρ tok (irrRoleAdd name) Q L₀)
        etcdserverpb.AuthRoleAddResponse.ty) resp err }}

/-- `spec`'s instance at `raftRequest.spec` with auth on (`authRaftOk_on`). -/
theorem EtcdServer.RoleAdd.spec_on
    (h : EtcdServer.RoleAdd.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.RoleAdd.specOn (GF := GF) (hG := hG) := by
  intro s E ρ ctx tok cd Qa L₀ r name F
  let Hh := adminHistAu (GF := GF) s E ρ tok (irrRoleAdd name) Qa L₀
  wp_start_folded as ⟨#Hreq, #Hruf, %Hn, HP⟩
  ihave #Hc : authRaftOk s ctx (irrRoleAdd name) etcdserverpb.AuthRoleAddResponse.ty (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleAdd name) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleAdd name) Qa L₀)
        (adminHistAu s E ρ tok (irrRoleAdd name) Qa L₀) etcdserverpb.AuthRoleAddResponse.ty) $$ []
  · iapply authRaftOk_on hRR s E ρ ctx tok cd (irrRoleAdd name) F _ _ Qa L₀ _ rfl rfl (adminPropOk_roleAdd name Hn)
      rfl (adminHistAu_restore _ _ _ _ _ _ _) (fun _ _ => .rfl)
  wp_apply h s ctx r name (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleAdd name) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleAdd name) Qa L₀)
        (adminHistAu s E ρ tok (irrRoleAdd name) Qa L₀) etcdserverpb.AuthRoleAddResponse.ty) $$ [HP] as %resp %err H
  · iframe # HP
  iapply HΦ
  iexact H

/-- **`s.UserGrantRole(ctx, r)` with auth on** (the auth plan's E3w, 2026-10-27; `AdminOn.lean`): `spec`
with its contract `raftRequest.spec` with auth on's (`authRaftOk_on`), the request admitted (`adminPropOk`; nomode D3: any user name, which the store rewrites only when the user exists);
the outcome `authEntryOut` of `adminOutOn`: on success, the request applied at the committed prefix
`L` before its entry (`appliedOkM true`), the auth state after it published (`pubAfterM true`) and
its step determinate there (`adminQh`), with (5b) the result `Q` of its client's update of the
auth history (`histAu`) if its entry is recorded; else the apply thread's error, or the request
perhaps proposed. -/
abbrev EtcdServer.UserGrantRole.specOn : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF))
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (user role : GoString) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ apply.authUserGrantRoleIs r (user, role) ∗
      apply.ufRoIs etcdserverpb.AuthUserGrantRoleRequest r ∗
      adminPreOn s E ρ ctx tok cd F
        (adminHistAu s E ρ tok (irrUserGrantRole user role) Q L₀) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"UserGrantRole"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗
      authEntryOut (adminOutOn s E ρ tok (irrUserGrantRole user role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserGrantRole user role) Q L₀)
        (adminHistAu s E ρ tok (irrUserGrantRole user role) Q L₀)
        etcdserverpb.AuthUserGrantRoleResponse.ty) resp err }}

/-- `spec`'s instance at `raftRequest.spec` with auth on (`authRaftOk_on`). -/
theorem EtcdServer.UserGrantRole.spec_on
    (h : EtcdServer.UserGrantRole.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.UserGrantRole.specOn (GF := GF) (hG := hG) := by
  intro s E ρ ctx tok cd Qa L₀ r user role F
  let Hh := adminHistAu (GF := GF) s E ρ tok (irrUserGrantRole user role) Qa L₀
  wp_start_folded as ⟨#Hreq, #Hruf, HP⟩
  ihave #Hc : authRaftOk s ctx (irrUserGrantRole user role) etcdserverpb.AuthUserGrantRoleResponse.ty (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrUserGrantRole user role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserGrantRole user role) Qa L₀)
        (adminHistAu s E ρ tok (irrUserGrantRole user role) Qa L₀) etcdserverpb.AuthUserGrantRoleResponse.ty) $$ []
  · iapply authRaftOk_on hRR s E ρ ctx tok cd (irrUserGrantRole user role) F _ _ Qa L₀ _ rfl rfl (adminPropOk_userGrantRole user role)
      rfl (adminHistAu_restore _ _ _ _ _ _ _) (fun _ _ => .rfl)
  wp_apply h s ctx r user role (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrUserGrantRole user role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserGrantRole user role) Qa L₀)
        (adminHistAu s E ρ tok (irrUserGrantRole user role) Qa L₀) etcdserverpb.AuthUserGrantRoleResponse.ty) $$ [HP] as %resp %err H
  · iframe # HP
  iapply HΦ
  iexact H

/-- **`s.RoleGrantPermission(ctx, r)` with auth on** (the auth plan's E3z, 2026-10-27; `AdminOn.lean`): `spec`
with its contract `raftRequest.spec` with auth on's (`authRaftOk_on`), the request admitted (`adminPropOk`; nomode D3: any role name, which the store rewrites only when the role exists);
the outcome `authEntryOut` of `adminOutOn`: on success, the request applied at the committed prefix
`L` before its entry (`appliedOkM true`), the auth state after it published (`pubAfterM true`) and
its step determinate there (`adminQh`), with (5b) the result `Q` of its client's update of the
auth history (`histAu`) if its entry is recorded; else the apply thread's error, or the request
perhaps proposed. -/
abbrev EtcdServer.RoleGrantPermission.specOn : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF))
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (name : GoString) (w : Option auth.PermW) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ apply.authRoleGrantPermissionIs r (name, w) ∗
      apply.ufRoIs etcdserverpb.AuthRoleGrantPermissionRequest r ∗
      adminPreOn s E ρ ctx tok cd F
        (adminHistAu s E ρ tok (irrRoleGrantPermission name w) Q L₀) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"RoleGrantPermission"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗
      authEntryOut (adminOutOn s E ρ tok (irrRoleGrantPermission name w) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleGrantPermission name w) Q L₀)
        (adminHistAu s E ρ tok (irrRoleGrantPermission name w) Q L₀)
        etcdserverpb.AuthRoleGrantPermissionResponse.ty) resp err }}

/-- `spec`'s instance at `raftRequest.spec` with auth on (`authRaftOk_on`). -/
theorem EtcdServer.RoleGrantPermission.spec_on
    (h : EtcdServer.RoleGrantPermission.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.RoleGrantPermission.specOn (GF := GF) (hG := hG) := by
  intro s E ρ ctx tok cd Qa L₀ r name w F
  let Hh := adminHistAu (GF := GF) s E ρ tok (irrRoleGrantPermission name w) Qa L₀
  wp_start_folded as ⟨#Hreq, #Hruf, HP⟩
  ihave #Hc : authRaftOk s ctx (irrRoleGrantPermission name w) etcdserverpb.AuthRoleGrantPermissionResponse.ty (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleGrantPermission name w) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleGrantPermission name w) Qa L₀)
        (adminHistAu s E ρ tok (irrRoleGrantPermission name w) Qa L₀) etcdserverpb.AuthRoleGrantPermissionResponse.ty) $$ []
  · iapply authRaftOk_on hRR s E ρ ctx tok cd (irrRoleGrantPermission name w) F _ _ Qa L₀ _ rfl rfl (adminPropOk_roleGrantPermission name w)
      rfl (adminHistAu_restore _ _ _ _ _ _ _) (fun _ _ => .rfl)
  wp_apply h s ctx r name w (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleGrantPermission name w) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleGrantPermission name w) Qa L₀)
        (adminHistAu s E ρ tok (irrRoleGrantPermission name w) Qa L₀) etcdserverpb.AuthRoleGrantPermissionResponse.ty) $$ [HP] as %resp %err H
  · iframe # HP
  iapply HΦ
  iexact H

/-- **`s.AuthDisable(ctx, r)` with auth on** (#101 item 6, 2026-12-21; as `RoleAdd.specOn`): `spec` with its
contract `raftRequest.spec` with auth on's (`authRaftOk_on`), the request admitted (`adminPropOk`); the outcome
`authEntryOut` of `adminOutOn`. -/
abbrev EtcdServer.AuthDisable.specOn : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF))
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜r ≠ null⌝ ∗
      apply.ufRoIs etcdserverpb.AuthDisableRequest r ∗
      adminPreOn s E ρ ctx tok cd F
        (adminHistAu s E ρ tok irrAuthDisable Q L₀) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"AuthDisable"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗
      authEntryOut (adminOutOn s E ρ tok irrAuthDisable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthDisable Q L₀)
        (adminHistAu s E ρ tok irrAuthDisable Q L₀)
        etcdserverpb.AuthDisableResponse.ty) resp err }}

/-- `spec`'s instance at `raftRequest.spec` with auth on (`authRaftOk_on`). -/
theorem EtcdServer.AuthDisable.spec_on
    (h : EtcdServer.AuthDisable.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.AuthDisable.specOn (GF := GF) (hG := hG) := by
  intro s E ρ ctx tok cd Qa L₀ r F
  let Hh := adminHistAu (GF := GF) s E ρ tok irrAuthDisable Qa L₀
  wp_start_folded as ⟨%Hr, #Hruf, HP⟩
  ihave #Hc : authRaftOk s ctx irrAuthDisable etcdserverpb.AuthDisableResponse.ty (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok irrAuthDisable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthDisable Qa L₀)
        (adminHistAu s E ρ tok irrAuthDisable Qa L₀) etcdserverpb.AuthDisableResponse.ty) $$ []
  · iapply authRaftOk_on hRR s E ρ ctx tok cd irrAuthDisable F _ _ Qa L₀ _ rfl rfl adminPropOk_authDisable
      rfl (adminHistAu_restore _ _ _ _ _ _ _) (fun _ _ => .rfl)
  wp_apply h s ctx r (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok irrAuthDisable F (adminQhL ρ.raft.raft.log ρ.kv irrAuthDisable Qa L₀)
        (adminHistAu s E ρ tok irrAuthDisable Qa L₀) etcdserverpb.AuthDisableResponse.ty) $$ [HP] as %resp %err H
  · iframe # HP
    try (ipureintro; assumption)
  iapply HΦ
  iexact H

/-- **`s.UserDelete(ctx, r)` with auth on** (#101 item 6, 2026-12-21; as `RoleAdd.specOn`): `spec` with its
contract `raftRequest.spec` with auth on's (`authRaftOk_on`), the request admitted (`adminPropOk`); the outcome
`authEntryOut` of `adminOutOn`. -/
abbrev EtcdServer.UserDelete.specOn : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF))
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (name : GoString) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ apply.authUserDeleteIs r name ∗
      apply.ufRoIs etcdserverpb.AuthUserDeleteRequest r ∗
      adminPreOn s E ρ ctx tok cd F
        (adminHistAu s E ρ tok (irrUserDelete name) Q L₀) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"UserDelete"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗
      authEntryOut (adminOutOn s E ρ tok (irrUserDelete name) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserDelete name) Q L₀)
        (adminHistAu s E ρ tok (irrUserDelete name) Q L₀)
        etcdserverpb.AuthUserDeleteResponse.ty) resp err }}

/-- `spec`'s instance at `raftRequest.spec` with auth on (`authRaftOk_on`). -/
theorem EtcdServer.UserDelete.spec_on
    (h : EtcdServer.UserDelete.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.UserDelete.specOn (GF := GF) (hG := hG) := by
  intro s E ρ ctx tok cd Qa L₀ r name F
  let Hh := adminHistAu (GF := GF) s E ρ tok (irrUserDelete name) Qa L₀
  wp_start_folded as ⟨#Hreq, #Hruf, HP⟩
  ihave #Hc : authRaftOk s ctx (irrUserDelete name) etcdserverpb.AuthUserDeleteResponse.ty (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrUserDelete name) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserDelete name) Qa L₀)
        (adminHistAu s E ρ tok (irrUserDelete name) Qa L₀) etcdserverpb.AuthUserDeleteResponse.ty) $$ []
  · iapply authRaftOk_on hRR s E ρ ctx tok cd (irrUserDelete name) F _ _ Qa L₀ _ rfl rfl (adminPropOk_userDelete name)
      rfl (adminHistAu_restore _ _ _ _ _ _ _) (fun _ _ => .rfl)
  wp_apply h s ctx r name (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrUserDelete name) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserDelete name) Qa L₀)
        (adminHistAu s E ρ tok (irrUserDelete name) Qa L₀) etcdserverpb.AuthUserDeleteResponse.ty) $$ [HP] as %resp %err H
  · iframe # HP
    try (ipureintro; assumption)
  iapply HΦ
  iexact H

/-- **`s.UserRevokeRole(ctx, r)` with auth on** (#101 item 6, 2026-12-21; as `RoleAdd.specOn`): `spec` with its
contract `raftRequest.spec` with auth on's (`authRaftOk_on`), the request admitted (`adminPropOk`); the outcome
`authEntryOut` of `adminOutOn`. -/
abbrev EtcdServer.UserRevokeRole.specOn : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF))
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (name role : GoString) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ apply.authUserRevokeRoleIs r (name, role) ∗
      apply.ufRoIs etcdserverpb.AuthUserRevokeRoleRequest r ∗
      adminPreOn s E ρ ctx tok cd F
        (adminHistAu s E ρ tok (irrUserRevokeRole name role) Q L₀) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"UserRevokeRole"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗
      authEntryOut (adminOutOn s E ρ tok (irrUserRevokeRole name role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserRevokeRole name role) Q L₀)
        (adminHistAu s E ρ tok (irrUserRevokeRole name role) Q L₀)
        etcdserverpb.AuthUserRevokeRoleResponse.ty) resp err }}

/-- `spec`'s instance at `raftRequest.spec` with auth on (`authRaftOk_on`). -/
theorem EtcdServer.UserRevokeRole.spec_on
    (h : EtcdServer.UserRevokeRole.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.UserRevokeRole.specOn (GF := GF) (hG := hG) := by
  intro s E ρ ctx tok cd Qa L₀ r name role F
  let Hh := adminHistAu (GF := GF) s E ρ tok (irrUserRevokeRole name role) Qa L₀
  wp_start_folded as ⟨#Hreq, #Hruf, HP⟩
  ihave #Hc : authRaftOk s ctx (irrUserRevokeRole name role) etcdserverpb.AuthUserRevokeRoleResponse.ty (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrUserRevokeRole name role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserRevokeRole name role) Qa L₀)
        (adminHistAu s E ρ tok (irrUserRevokeRole name role) Qa L₀) etcdserverpb.AuthUserRevokeRoleResponse.ty) $$ []
  · iapply authRaftOk_on hRR s E ρ ctx tok cd (irrUserRevokeRole name role) F _ _ Qa L₀ _ rfl rfl (adminPropOk_userRevokeRole name role)
      rfl (adminHistAu_restore _ _ _ _ _ _ _) (fun _ _ => .rfl)
  wp_apply h s ctx r name role (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrUserRevokeRole name role) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserRevokeRole name role) Qa L₀)
        (adminHistAu s E ρ tok (irrUserRevokeRole name role) Qa L₀) etcdserverpb.AuthUserRevokeRoleResponse.ty) $$ [HP] as %resp %err H
  · iframe # HP
    try (ipureintro; assumption)
  iapply HΦ
  iexact H

/-- **`s.RoleRevokePermission(ctx, r)` with auth on** (#101 item 6, 2026-12-21; as `RoleAdd.specOn`): `spec` with its
contract `raftRequest.spec` with auth on's (`authRaftOk_on`), the request admitted (`adminPropOk`); the outcome
`authEntryOut` of `adminOutOn`. -/
abbrev EtcdServer.RoleRevokePermission.specOn : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF))
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (role key rangeEnd : GoString) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ apply.authRoleRevokePermissionIs r (role, key, rangeEnd) ∗
      apply.ufRoIs etcdserverpb.AuthRoleRevokePermissionRequest r ∗
      adminPreOn s E ρ ctx tok cd F
        (adminHistAu s E ρ tok (irrRoleRevokePermission role key rangeEnd) Q L₀) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"RoleRevokePermission"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗
      authEntryOut (adminOutOn s E ρ tok (irrRoleRevokePermission role key rangeEnd) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleRevokePermission role key rangeEnd) Q L₀)
        (adminHistAu s E ρ tok (irrRoleRevokePermission role key rangeEnd) Q L₀)
        etcdserverpb.AuthRoleRevokePermissionResponse.ty) resp err }}

/-- `spec`'s instance at `raftRequest.spec` with auth on (`authRaftOk_on`). -/
theorem EtcdServer.RoleRevokePermission.spec_on
    (h : EtcdServer.RoleRevokePermission.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.RoleRevokePermission.specOn (GF := GF) (hG := hG) := by
  intro s E ρ ctx tok cd Qa L₀ r role key rangeEnd F
  let Hh := adminHistAu (GF := GF) s E ρ tok (irrRoleRevokePermission role key rangeEnd) Qa L₀
  wp_start_folded as ⟨#Hreq, #Hruf, HP⟩
  ihave #Hc : authRaftOk s ctx (irrRoleRevokePermission role key rangeEnd) etcdserverpb.AuthRoleRevokePermissionResponse.ty (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleRevokePermission role key rangeEnd) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleRevokePermission role key rangeEnd) Qa L₀)
        (adminHistAu s E ρ tok (irrRoleRevokePermission role key rangeEnd) Qa L₀) etcdserverpb.AuthRoleRevokePermissionResponse.ty) $$ []
  · iapply authRaftOk_on hRR s E ρ ctx tok cd (irrRoleRevokePermission role key rangeEnd) F _ _ Qa L₀ _ rfl rfl (adminPropOk_roleRevokePermission role key rangeEnd)
      rfl (adminHistAu_restore _ _ _ _ _ _ _) (fun _ _ => .rfl)
  wp_apply h s ctx r role key rangeEnd (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleRevokePermission role key rangeEnd) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleRevokePermission role key rangeEnd) Qa L₀)
        (adminHistAu s E ρ tok (irrRoleRevokePermission role key rangeEnd) Qa L₀) etcdserverpb.AuthRoleRevokePermissionResponse.ty) $$ [HP] as %resp %err H
  · iframe # HP
    try (ipureintro; assumption)
  iapply HΦ
  iexact H

/-- **`s.RoleDelete(ctx, r)` with auth on** (#101 item 6, 2026-12-21; as `RoleAdd.specOn`): `spec` with its
contract `raftRequest.spec` with auth on's (`authRaftOk_on`), the request admitted (`adminPropOk`); the outcome
`authEntryOut` of `adminOutOn`. -/
abbrev EtcdServer.RoleDelete.specOn : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF))
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (r : Loc) (role : GoString) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ apply.authRoleDeleteIs r role ∗
      apply.ufRoIs etcdserverpb.AuthRoleDeleteRequest r ∗
      adminPreOn s E ρ ctx tok cd F
        (adminHistAu s E ρ tok (irrRoleDelete role) Q L₀) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"RoleDelete"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗
      authEntryOut (adminOutOn s E ρ tok (irrRoleDelete role) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleDelete role) Q L₀)
        (adminHistAu s E ρ tok (irrRoleDelete role) Q L₀)
        etcdserverpb.AuthRoleDeleteResponse.ty) resp err }}

/-- `spec`'s instance at `raftRequest.spec` with auth on (`authRaftOk_on`). -/
theorem EtcdServer.RoleDelete.spec_on
    (h : EtcdServer.RoleDelete.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.RoleDelete.specOn (GF := GF) (hG := hG) := by
  intro s E ρ ctx tok cd Qa L₀ r role F
  let Hh := adminHistAu (GF := GF) s E ρ tok (irrRoleDelete role) Qa L₀
  wp_start_folded as ⟨#Hreq, #Hruf, HP⟩
  ihave #Hc : authRaftOk s ctx (irrRoleDelete role) etcdserverpb.AuthRoleDeleteResponse.ty (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleDelete role) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleDelete role) Qa L₀)
        (adminHistAu s E ρ tok (irrRoleDelete role) Qa L₀) etcdserverpb.AuthRoleDeleteResponse.ty) $$ []
  · iapply authRaftOk_on hRR s E ρ ctx tok cd (irrRoleDelete role) F _ _ Qa L₀ _ rfl rfl (adminPropOk_roleDelete role)
      rfl (adminHistAu_restore _ _ _ _ _ _ _) (fun _ _ => .rfl)
  wp_apply h s ctx r role (adminPreOn s E ρ ctx tok cd F Hh)
      (adminOutOn s E ρ tok (irrRoleDelete role) F (adminQhL ρ.raft.raft.log ρ.kv (irrRoleDelete role) Qa L₀)
        (adminHistAu s E ρ tok (irrRoleDelete role) Qa L₀) etcdserverpb.AuthRoleDeleteResponse.ty) $$ [HP] as %resp %err H
  · iframe # HP
    try (ipureintro; assumption)
  iapply HΦ
  iexact H


/-- **A mode-`on` `UserChangePassword`'s client update of the auth history** (#101 item 6; as `userAddHistAu`):
`adminHistAu` for every model of the request the handler may propose. -/
def changePwHistAu (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (name pw hpw : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) : IProp GF :=
  adminHistAuF s E ρ tok (changePwProposed name pw hpw) irrUserChangePassword Q L₀

/-- **What a mode-`on` `UserChangePassword` of `(name, pw, hpw)` answers** (#101 item 6; as `userAddOutOn`):
`adminOutOn` for the request the handler proposed, some model `m` of it (`changePwProposed name pw hpw`). -/
def changePwOutOn (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (F : mvcc.Log)
    (name pw hpw : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (l : Loc) (err : GoInterface) : IProp GF :=
  iprop(∃ m : apply.ChangePasswordModel, ⌜changePwProposed name pw hpw m⌝ ∗
    adminOutOn s E ρ tok (irrUserChangePassword m) F (adminQhL ρ.raft.raft.log ρ.kv (irrUserChangePassword m) Q L₀)
        (changePwHistAu s E ρ tok name pw hpw Q L₀)
      etcdserverpb.AuthUserChangePasswordResponse.ty l err)

/-- **`s.UserChangePassword(ctx, r)` with auth on** (#101 item 6, 2026-12-21; as `UserAdd.specOn`): `spec` with
its contract `raftRequest.spec` with auth on's (`authRaftOk_on`, for every model of the request it may
propose, `changePwProposed`), the request admitted (`adminPropOk`); the outcome: the hashing's error before any
proposal (`applyErrIs`, `adminPreOn` back), or `authEntryOut` of `changePwOutOn`. -/
abbrev EtcdServer.UserChangePassword.specOn : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF)) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (ast : GoInterfaceOk)
    (r : Loc) (name pw hpw : GoString) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef EtcdServer go!"authStore" s ↦□ GoInterface.ok ast ∗
      bcryptCostOk ast ∗
      ⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Name" r ↦□ name ∗
      apply.ufRoIs etcdserverpb.AuthUserChangePasswordRequest r ∗
      structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Password" r ↦ pw ∗
      structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"HashedPassword" r ↦ hpw ∗
      adminPreOn s E ρ ctx tok cd F (changePwHistAu s E ρ tok name pw hpw Q L₀) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"UserChangePassword"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
        adminPreOn s E ρ ctx tok cd F (changePwHistAu s E ρ tok name pw hpw Q L₀)) ∨
      (applyErrIs err ∗ authEntryOut (changePwOutOn s E ρ tok F name pw hpw Q L₀) resp err) }}

/-- `spec`'s instance at `raftRequest.spec` with auth on (`authRaftOk_on`, for every model of the request). -/
theorem EtcdServer.UserChangePassword.spec_on
    (h : EtcdServer.UserChangePassword.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) :
    EtcdServer.UserChangePassword.specOn (GF := GF) (hG := hG) := by
  intro s E ρ ctx tok cd Qa L₀ ast r name pw hpw F
  wp_start_folded as ⟨#Hast, #Hcost, %Hrnn, #HN, #Hruf, Hpw, Hhpw, HP⟩
  ihave #Hc : □ (∀ m : apply.ChangePasswordModel, ⌜changePwProposed name pw hpw m⌝ →
      authRaftOk s ctx (irrUserChangePassword m) etcdserverpb.AuthUserChangePasswordResponse.ty
        (adminPreOn s E ρ ctx tok cd F (changePwHistAu s E ρ tok name pw hpw Qa L₀))
        (changePwOutOn s E ρ tok F name pw hpw Qa L₀)) $$ []
  · imodintro
    iintro %m %Hm
    iapply authRaftOk_on hRR s E ρ ctx tok cd (irrUserChangePassword m) F _ _ Qa L₀ _ rfl rfl
      (adminPropOk_userChangePassword m) rfl
      (by
        unfold changePwHistAu
        exact adminHistAuF_restore s E ρ tok (changePwProposed name pw hpw) irrUserChangePassword Qa L₀ m Hm)
    iintro %l %err H
    iunfold changePwOutOn
    iexists m
    iframe H
    ipureintro; exact Hm
  wp_apply h s ctx ast r name pw hpw
      (adminPreOn s E ρ ctx tok cd F (changePwHistAu s E ρ tok name pw hpw Qa L₀))
      (changePwOutOn s E ρ tok F name pw hpw Qa L₀) $$ [Hpw Hhpw HP] as %resp %err H
  · iframe # Hpw Hhpw HP
    ipureintro; exact Hrnn
  iapply HΦ
  iexact H

end admin

end EtcdGrove
end Perennial
