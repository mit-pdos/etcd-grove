/-
**The authAdmin workload's ghost state** (#101 item 6, `examples/etcd/dist/client/authadmin.go`): the orchestrator is
the auth history's only writer, and it sends its nineteen administration requests one at a time, each request's
history update (`histAu1`) firing at most once (the client sends a request again only after a refusal, which gives
the update back), and every error ends the workload. The history is kept exact, request by request:

- `aaInv`: an invariant holding the client's view of the history `hs` and half of a phase variable `(k, H)` (the
  requests sent so far and the history after them): `hs = H`, or `H` followed by one state of view `aaV (k+1)`
  that the `k`-th request's update recorded, which deposited there a quarter of the phase and the fire token;
- `aaSess k Lc` (the orchestrator's, between requests): the other half of the phase at `(k, admStates Lc)`, the
  fire token, and the requested log's lower bound `Lc` whose history is `H` and whose auth state is of view `aaV k`;
- `aaSess_call`: the session turned into the `k`-th request's update (a quarter of the phase and the token) and
  `aaPend` (the other quarter); `aaPend_done`: the request's success (`adminRepliedDL` at the caller's lower bound
  `Lc`) gives the session of `k+1` (the update fired: the reply's `Q`, or, if the reply says the entry was not
  recorded, the step at the exact current state, which changes it, `aa_moves`, a contradiction);
- `aaSess_fixed`: between requests a requested log extending `Lc` has `Lc`'s auth state; the probes' refutations
  (`aaSess_write_refused`, `aaSess_read_refused`) follow, and so does that of a login with the old password after
  the change (`aaSess_oldpw_refused`; `aaPwFits k` beside the view follows `w`'s stored password), and that of a
  permitted principal's request (`aaSess_not_refused`: `refusedD`'s reason refuted at the session's state, `aaOpen`).
- `aaKV`: the KV state in an invariant, from which every write's update is offered (`aaKV_writeAuD`).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthAdminModel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnceDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LoginFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.RefusedDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.SetupInv
public import Proof.errors.EtcdErrorCmp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net auth go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist etcd_dist.authd

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- The namespace of the workload's invariant. -/
def aaN : Namespace := nroot .@ "authadmin"
/-- The namespace of the KV state's invariant. -/
def aaKN : Namespace := nroot .@ "authadmin_kv"

theorem aaN_mask : (↑aaN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  exact ⟨⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot (by decide) p ⟨hp, h'⟩⟩,
    fun h' => ndot_ne_disjoint nroot (by decide) p ⟨hp, h'⟩⟩

theorem aaKN_mask : (↑aaKN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  exact ⟨⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot (by decide) p ⟨hp, h'⟩⟩,
    fun h' => ndot_ne_disjoint nroot (by decide) p ⟨hp, h'⟩⟩

/-- The workload's requests carry no KV field (so no range end `[0]`). -/
theorem aaRq_noZero (k : Nat) (rq : apply.IRRModel) (hq : aaRq k rq) : irrNoZeroEnd rq := by
  match k, hq with
  | 0, h => obtain ⟨um, rfl, -⟩ := h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 1, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 2, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 3, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 4, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 5, h => obtain ⟨um, rfl, -⟩ := h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 6, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 7, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 8, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 9, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 10, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 11, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 12, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 13, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 14, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 15, h => obtain ⟨cm, rfl, -⟩ := h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 16, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 17, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl
  | 18, h => subst h; exact irrNoZeroEnd_admin _ rfl rfl rfl

/-- The workload's requests need the admin permission. -/
theorem aaRq_needAdmin (k : Nat) (rq : apply.IRRModel) (hq : aaRq k rq) (hm : apply.HeaderModel) :
    apply.needAdminPermission (apply.withHeader rq hm) = true := by
  apply needAdminPermission_of_adminDispatchKind
  rw [dispatchKind_withHeader]
  match k, hq with
  | 0, h => obtain ⟨um, rfl, -⟩ := h; simp [apply.dispatchKind, irrUserAdd, apply.irrEmpty, adminDispatchKind]
  | 1, h => subst h; simp [apply.dispatchKind, irrUserGrantRole, apply.irrEmpty, adminDispatchKind]
  | 2, h => subst h; simp [apply.dispatchKind, irrAuthEnable, apply.irrEmpty, adminDispatchKind]
  | 3, h => subst h; simp [apply.dispatchKind, irrRoleAdd, apply.irrEmpty, adminDispatchKind]
  | 4, h => subst h; simp [apply.dispatchKind, irrRoleGrantPermission, apply.irrEmpty, adminDispatchKind]
  | 5, h => obtain ⟨um, rfl, -⟩ := h; simp [apply.dispatchKind, irrUserAdd, apply.irrEmpty, adminDispatchKind]
  | 6, h => subst h; simp [apply.dispatchKind, irrUserGrantRole, apply.irrEmpty, adminDispatchKind]
  | 7, h => subst h; simp [apply.dispatchKind, irrRoleRevokePermission, apply.irrEmpty, adminDispatchKind]
  | 8, h => subst h; simp [apply.dispatchKind, irrRoleGrantPermission, apply.irrEmpty, adminDispatchKind]
  | 9, h => subst h; simp [apply.dispatchKind, irrUserRevokeRole, apply.irrEmpty, adminDispatchKind]
  | 10, h => subst h; simp [apply.dispatchKind, irrUserGrantRole, apply.irrEmpty, adminDispatchKind]
  | 11, h => subst h; simp [apply.dispatchKind, irrRoleDelete, apply.irrEmpty, adminDispatchKind]
  | 12, h => subst h; simp [apply.dispatchKind, irrRoleAdd, apply.irrEmpty, adminDispatchKind]
  | 13, h => subst h; simp [apply.dispatchKind, irrRoleGrantPermission, apply.irrEmpty, adminDispatchKind]
  | 14, h => subst h; simp [apply.dispatchKind, irrUserGrantRole, apply.irrEmpty, adminDispatchKind]
  | 15, h => obtain ⟨cm, rfl, -⟩ := h
             simp [apply.dispatchKind, irrUserChangePassword, apply.irrEmpty, adminDispatchKind]
  | 16, h => subst h; simp [apply.dispatchKind, irrUserDelete, apply.irrEmpty, adminDispatchKind]
  | 17, h => subst h; simp [apply.dispatchKind, irrAuthDisable, apply.irrEmpty, adminDispatchKind]
  | 18, h => subst h; simp [apply.dispatchKind, irrAuthEnable, apply.irrEmpty, adminDispatchKind]

theorem prefix_antisymm' {α : Type _} {a b : List α} (h1 : a <+: b) (h2 : b <+: a) : a = b :=
  h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le)

theorem getLastD_snoc' {α : Type _} (l : List α) (x d : α) : (l ++ [x]).getLastD d = x := by
  simp [List.getLastD_eq_getLast?]

/-! ### The probes' requests -/

/-- The probes' put: plain, no lease. -/
theorem aa_put_ok (key : GoString) :
    ¬ (opPutModel key go!"v" []).putPanics ∧ (opPutModel key go!"v" []).t = W64 2 ∧
      ((putWireOf (opPutModel key go!"v" [])).leaseID = W64 0 ∨ False) := by
  refine ⟨?_, ?_, Or.inl ?_⟩ <;>
    simp [OpFull.putPanics, opPutModel, opFold, OpFull.putInit, OpFull.newOp, OpModel.zero, putWireOf]

/-- The probes' put needs the write of its key. -/
theorem aa_put_probe (key : GoString) :
    ∀ p ∈ apply.putPerms (putWireOf (opPutModel (go!"au/" ++ key) go!"v" [])), aaProbe p := by
  intro p hp
  rw [show apply.putPerms (putWireOf (opPutModel (go!"au/" ++ key) go!"v" [])) = [(go!"au/" ++ key, [], .write)]
    from rfl] at hp
  exact Or.inl ⟨key, List.mem_singleton.1 hp⟩

/-- The probes' read needs the read of `[au/, au0)`. -/
theorem aa_get_probe :
    ∀ p ∈ [((go!"au/" : GoString), (go!"au0" : GoString), PermType.read)], aaProbe p := by
  intro p hp
  exact Or.inr (List.mem_singleton.1 hp)

/-- The probes' linearizable read of `[au/, au0)`. -/
theorem aa_get_ok :
    (¬ opGetPanics [withRangeM go!"au0"] ∧ (opGetModel go!"au/" [withRangeM go!"au0"]).t = W64 1 ∧
      (rangeWireOf (opGetModel go!"au/" [withRangeM go!"au0"])).base.serializable = false) ∧
    (opGetModel go!"au/" [withRangeM go!"au0"]).base.sortSet = false ∧
    opSizeOk (opGetModel go!"au/" [withRangeM go!"au0"]) := by
  refine ⟨⟨by simp [opGetPanics, opFold, withRangeM, OpFull.newOp, OpModel.zero], rfl, ?_⟩, rfl, ?_⟩
  · rfl
  · exact opSizeOk_opGetModel (K := 2 ^ 28) (E := 2 ^ 28) (V := 0)
      (optsKeep_cons (withRangeM_keep (by decide)) (optsKeep_nil _ _ _)) (by decide) (by decide)

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The fire token: whoever may still record the current request's step. -/
def aaTok (γf : GName) : IProp GF := ghostVar γf (1 : Qp) (0 : Nat)

instance aaTok_timeless (γf : GName) : Timeless (aaTok (GF := GF) γf) := by
  unfold aaTok; infer_instance

instance aa_srvReqLogLb_timeless (γ : ServerRaftNames) (L : List EntryModel) :
    Timeless (srvReqLogLb (GF := GF) γ L) := by
  unfold srvReqLogLb; infer_instance

/-- **The workload's invariant** (see the file header). -/
def aaInv (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) : IProp GF :=
  inv aaN iprop(∃ (hs H : List AuthState) (k : Nat), authHistView Γ.kv hs ∗
    ghostVar γp (1 : Qp).half (k, H) ∗
    (⌜hs = H⌝ ∨ ∃ (s : AuthState) (Lc : List EntryModel),
      ⌜hs = H ++ [s] ∧ aaFits (aaV (k + 1)) s ∧ aaPwFits (k + 1) s ∧ admStates Γ.kv Lc = H ++ [s]⌝ ∗
      srvReqLogLb γR Lc ∗ ghostVar γp (1 : Qp).half.half (k, H) ∗ aaTok γf))

instance aaInv_persistent (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) :
    Persistent (aaInv (GF := GF) Γ γR γp γf) := by
  unfold aaInv; infer_instance

/-- **The orchestrator's session between requests**, after `k` of them, at the lower bound `Lc`. -/
def aaSess (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) (k : Nat) (Lc : List EntryModel) :
    IProp GF :=
  iprop(aaInv Γ γR γp γf ∗ kvInv γR Γ.kv ∗ srvReqLogLb γR Lc ∗
    ghostVar γp (1 : Qp).half (k, admStates Γ.kv Lc) ∗ aaTok γf ∗ ⌜aaFits (aaV k) (kvAuth Γ.kv Lc) ∧ aaPwFits k (kvAuth Γ.kv Lc)⌝)

/-- **The orchestrator's part while the `k`-th request is out.** -/
def aaPend (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) (k : Nat) (Lc : List EntryModel) :
    IProp GF :=
  iprop(aaInv Γ γR γp γf ∗ kvInv γR Γ.kv ∗ srvReqLogLb γR Lc ∗
    ghostVar γp (1 : Qp).half.half (k, admStates Γ.kv Lc) ∗ ⌜aaFits (aaV k) (kvAuth Γ.kv Lc) ∧ aaPwFits k (kvAuth Γ.kv Lc)⌝)

/-- **The updates' result**: the history after the recorded entry is a lower bound. -/
def aaQ (Γ : DistView) : List AuthState → IProp GF :=
  fun hs => iprop(∃ s : AuthState, authHistLb Γ.kv (hs ++ [s]))

instance aaQ_persistent (Γ : DistView) (hs : List AuthState) : Persistent (aaQ (GF := GF) Γ hs) := by
  unfold aaQ; infer_instance

/-- **The KV state's invariant**, whose writes' updates the workload offers (it checks no KV state). -/
def aaKV (Γ : DistView) : IProp GF := inv aaKN iprop(∃ σ : KVState, etcdKV Γ.kv σ)

instance aaKV_persistent (Γ : DistView) : Persistent (aaKV (GF := GF) Γ) := by
  unfold aaKV; infer_instance

theorem aaSess_lb (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) (k : Nat) (Lc : List EntryModel) :
    aaSess (GF := GF) Γ γR γp γf k Lc ⊢ srvReqLogLb γR Lc := by
  unfold aaSess
  iintro ⟨-, -, #H, -⟩
  iexact H

theorem aaSess_lb2 (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) (k : Nat) (Lc : List EntryModel) :
    aaSess (GF := GF) Γ γR γp γf k Lc ⊢ aaSess Γ γR γp γf k Lc ∗ srvReqLogLb γR Lc := by
  unfold aaSess
  iintro ⟨#Hi, #Hkv, #H, Hp, Hf, %hf⟩
  iframe Hi Hkv H Hp Hf
  ipureintro; exact hf

theorem aaTok_excl (γf : GName) : ⊢ aaTok (GF := GF) γf -∗ aaTok γf -∗ False := by
  unfold aaTok
  iintro H1 H2
  ihave %h := ghostVar_valid_2 γf _ _ _ _ $$ H1 H2
  exact absurd h.1 (Qp_one_add_not_le _)

/-- **The session at the start** (the boot history, no request sent). -/
theorem aaSess_alloc (Γ : DistView) (γR : ServerRaftNames) :
    ⊢ kvInv (GF := GF) γR Γ.kv -∗ srvReqLogLb γR [] -∗ authHistView Γ.kv [srvAuthSt0] ={⊤}=∗
      ∃ γp γf, aaSess Γ γR γp γf 0 [] := by
  iintro #Hkv #HL0 Hv
  have hadm : admStates Γ.kv [] = [srvAuthSt0] := rfl
  have hka : kvAuth Γ.kv [] = srvAuthSt0 := by
    rw [← admStates_getLastD Γ.kv [] srvAuthSt0, hadm]; rfl
  imod (ghostVar_alloc (GF := GF) ((0 : Nat), [srvAuthSt0])) with ⟨%γp, Hp⟩
  imod (ghostVar_alloc (GF := GF) (0 : Nat)) with ⟨%γf, Hf⟩
  icases (ghostVar_split_half (GF := GF) γp 1 ((0 : Nat), [srvAuthSt0])).1 $$ Hp with ⟨Hp1, Hp2⟩
  imod (inv_alloc aaN ⊤ iprop(∃ (hs H : List AuthState) (k : Nat), authHistView Γ.kv hs ∗
    ghostVar γp (1 : Qp).half (k, H) ∗
    (⌜hs = H⌝ ∨ ∃ (s : AuthState) (Lc : List EntryModel),
      ⌜hs = H ++ [s] ∧ aaFits (aaV (k + 1)) s ∧ aaPwFits (k + 1) s ∧ admStates Γ.kv Lc = H ++ [s]⌝ ∗
      srvReqLogLb γR Lc ∗ ghostVar γp (1 : Qp).half.half (k, H) ∗ aaTok γf))) $$ [Hv Hp1] with #Hi
  · inext
    iexists [srvAuthSt0], [srvAuthSt0], 0
    iframe Hv Hp1
    ileft; ipureintro; rfl
  imodintro
  iexists γp, γf
  unfold aaSess aaInv aaTok
  iframe Hi Hkv HL0 Hf
  rw [hadm, hka]
  iframe Hp2
  ipureintro
  exact ⟨srvAuthSt0_fits, aaPwFits_early 0 _ (by omega)⟩

/-- **The `k`-th request's update** (fired at most once), from the invariant, a quarter of the phase and the
fire token. -/
theorem aa_histAu1 (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) (k : Nat) (Lc : List EntryModel)
    (Gb : apply.HeaderModel → IProp GF) (rq : apply.IRRModel) (hq : aaRq k rq)
    (hf : aaFits (aaV k) (kvAuth Γ.kv Lc)) (hpw : aaPwFits k (kvAuth Γ.kv Lc)) :
    ⊢ aaInv (GF := GF) Γ γR γp γf -∗ ghostVar γp (1 : Qp).half.half (k, admStates Γ.kv Lc) -∗ aaTok γf -∗
      histAu1 γR Γ.kv Gb rq (aaQ Γ) := by
  iintro #Hi Hq Hf
  unfold histAu1
  iauintro
  unfold atomic_acc
  have h1 := aaN_mask
  iunfold aaInv at Hi
  iinv Hi with >Hb Hclose
  icases Hb with ⟨%hs, %H, %k', Hv, Hg, Hbr⟩
  ihave %Hag := ghostVar_agree γp _ _ _ _ $$ Hg Hq
  obtain ⟨hk', hH'⟩ := Prod.mk.inj Hag
  subst k' H
  icases Hbr with (%Hhs | ⟨%s, %Lc', %Hp, #HLc', Hq', Hf'⟩)
  rotate_left
  · iexfalso; iapply aaTok_excl γf $$ Hf Hf'
  subst Hhs
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑aaN
    from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_nil, Std.Tele.app, ULift.down]
  iexists admStates Γ.kv Lc
  iframe Hv
  isplit
  · iintro Hv
    imod Hclose2 with -
    imod Hclose $$ [Hv Hg] with -
    · inext; iexists _, _, k; iframe Hv Hg; ileft; ipureintro; rfl
    imodintro; iframe Hq Hf
  · iintro ⟨%hm, %L, %e, -, #HL, #HLe, %Hp, Hv⟩
    imod Hclose2 with -
    obtain ⟨hdec, hL, -, hdet, hL'⟩ := Hp
    have hch := etcd_auth.hist_changed Γ.kv L e _ _ _ hL hL' hdec
    have hlast : (admStates Γ.kv Lc).getLastD srvAuthSt0 = kvAuth Γ.kv Lc := admStates_getLastD _ _ _
    rw [hlast] at hch hL' ⊢
    have hfit := aa_next k rq hq hm _ _ hf (etcd_auth.adminStateR_adminNext _ _ (by rw [← hlast]; exact hdet)) hch
    have hfitP := aaPw_next k rq hq hm _ _ hpw (etcd_auth.adminStateR_adminNext _ _ (by rw [← hlast]; exact hdet)) hch
    ihave #Hlb := authHistView_lb Γ.kv _ $$ Hv
    imod Hclose $$ [Hv Hg Hq Hf] with -
    · inext
      iexists _, _, k
      iframe Hv Hg
      iright
      iexists _, L ++ [e]
      iframe HLe Hq Hf
      ipureintro
      exact ⟨rfl, hfit, hfitP, hL'⟩
    imodintro; imodintro
    iunfold aaQ
    iexists _
    iexact Hlb

/-- **The `k`-th request's update, for any of its request models.** -/
def aaUpd (Γ : DistView) (γR : ServerRaftNames) (k : Nat) (Gb : apply.HeaderModel → IProp GF) : IProp GF :=
  iprop(∀ rq : apply.IRRModel, ⌜aaRq k rq⌝ → histAu1 γR Γ.kv Gb rq (aaQ Γ))

theorem aaUpd_at (Γ : DistView) (γR : ServerRaftNames) (k : Nat) (Gb : apply.HeaderModel → IProp GF)
    (rq : apply.IRRModel) (hq : aaRq k rq) :
    aaUpd (GF := GF) Γ γR k Gb ⊢ histAu1 γR Γ.kv Gb rq (aaQ Γ) := by
  unfold aaUpd
  iintro H
  iapply H
  ipureintro; exact hq

/-- **The session turned into the `k`-th request's update and the part kept while it is out.** -/
theorem aaSess_call (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) (k : Nat) (Lc : List EntryModel)
    (Gb : apply.HeaderModel → IProp GF) :
    aaSess (GF := GF) Γ γR γp γf k Lc ⊢ aaUpd Γ γR k Gb ∗ aaPend Γ γR γp γf k Lc := by
  unfold aaSess aaPend aaUpd
  iintro ⟨#Hi, #Hkv, #HL, Hp, Hf, %hf⟩
  icases (ghostVar_split_half (GF := GF) γp (1 : Qp).half (k, admStates Γ.kv Lc)).1 $$ Hp with ⟨Hp1, Hp2⟩
  iframe Hi Hkv HL Hp2
  isplitl
  · iintro %rq %hq
    iapply (aa_histAu1 Γ γR γp γf k Lc Gb rq hq hf.1 hf.2) $$ Hi Hp1 Hf
  · ipureintro; exact hf

/-- **The `k`-th request's success at the caller's lower bound `Lc` gives the session of `k+1`.** -/
theorem aaPend_done [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName)
    (k : Nat) (Lc : List EntryModel) (P : Option GoString) (rq : apply.IRRModel) (hq : aaRq k rq) :
    ⊢ aaPend (GF := GF) Γ γR γp γf k Lc -∗ adminRepliedDL eps Γ γR P rq (aaQ Γ) Lc ={⊤}=∗
      ∃ Lc' : List EntryModel, aaSess Γ γR γp γf (k + 1) Lc' := by
  iintro Hpd Hr
  iunfold aaPend at Hpd
  icases Hpd with ⟨#Hi, #Hkv, #HL, Hq, %hf⟩
  iunfold adminRepliedDL at Hr
  icases Hr with ⟨%mid, %hm, %rq', %L, -, %Hw, #HLL, Hqh⟩
  obtain ⟨hpre, hwire, hdone, -⟩ := Hw
  have hrq := irrWireOf_eq rq rq' hm hwire (aaRq_noZero k rq hq)
  subst hrq
  have hok : adminStepOk (apply.withHeader rq hm) (kvAuth Γ.kv L)
      (adminNext (apply.withHeader rq hm) (kvAuth Γ.kv L)) := hdone (aaRq_needAdmin k rq hq hm)
  iunfold adminQh at Hqh
  icases Hqh with ⟨-, #Hrec⟩
  iunfold adminRecRes at Hrec
  icases Hrec with ⟨#Hlb, #Hrec⟩
  have h1 := aaN_mask
  iunfold aaInv at Hi
  iinv Hi with >Hb Hclose
  icases Hb with ⟨%hs, %H, %k', Hv, Hg, Hbr⟩
  ihave %Hag := ghostVar_agree γp _ _ _ _ $$ Hg Hq
  obtain ⟨hk', hH'⟩ := Prod.mk.inj Hag
  subst k' H
  icases Hbr with (%Hhs | ⟨%s, %Lc', %Hp, #HLc', Hq', Hf'⟩)
  · -- not fired: a contradiction
    subst Hhs
    ihave %Hpl := authHistView_prefix Γ.kv _ _ $$ [Hv Hlb]
    · iframe Hv Hlb
    have heq : admStates Γ.kv L = admStates Γ.kv Lc :=
      prefix_antisymm' Hpl (admStates_prefix Γ.kv Lc L hpre)
    have hka : kvAuth Γ.kv L = kvAuth Γ.kv Lc := srvAuthAtLog_of_admStates Γ.kv L Lc heq
    icases Hrec with (⟨-, #HQ⟩ | %Hnr)
    · iunfold aaQ at HQ
      icases HQ with ⟨%s, #HQ⟩
      ihave %Hp2 := authHistView_prefix Γ.kv _ _ $$ [Hv HQ]
      · iframe Hv HQ
      rw [heq] at Hp2
      have := Hp2.length_le
      simp only [List.length_append, List.length_singleton] at this
      omega
    · exfalso
      apply Hnr
      refine ⟨hok.1, ?_⟩
      exact aa_moves k rq hq hm _ _ (by rw [hka]; exact hf.1) hok
  · -- fired: the next session
    obtain ⟨rfl, hfit, hfitP, hadm⟩ := Hp
    ihave Hall : ghostVar γp (1 : Qp) (k, admStates Γ.kv Lc) $$ [Hg Hq Hq']
    · iapply (ghostVar_split_half (GF := GF) γp 1 _).2
      iframe Hg
      iapply (ghostVar_split_half (GF := GF) γp (1 : Qp).half _).2
      iframe Hq Hq'
    imod (ghostVar_update (GF := GF) (k + 1, admStates Γ.kv Lc') γp _) $$ Hall with Hall
    icases (ghostVar_split_half (GF := GF) γp 1 _).1 $$ Hall with ⟨Hg, Hs⟩
    imod Hclose $$ [Hv Hg] with -
    · inext
      iexists _, _, k + 1
      iframe Hv Hg
      ileft; ipureintro; exact hadm.symm
    imodintro
    iexists Lc'
    unfold aaSess aaInv
    iframe Hi Hkv HLc' Hs Hf'
    ipureintro
    rw [← admStates_getLastD Γ.kv Lc' srvAuthSt0, hadm, getLastD_snoc']
    exact ⟨hfit, hfitP⟩

/-- **Between requests, a requested log extending `Lc` has `Lc`'s auth state.** -/
theorem aaSess_fixed (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) (k : Nat) (Lc L : List EntryModel)
    (hpre : Lc <+: L) :
    ⊢ aaSess (GF := GF) Γ γR γp γf k Lc -∗ srvReqLogLb γR L ={⊤}=∗
      aaSess Γ γR γp γf k Lc ∗ ⌜kvAuth Γ.kv L = kvAuth Γ.kv Lc⌝ := by
  iintro Hs #HL
  iunfold aaSess at Hs
  icases Hs with ⟨#Hi, #Hkv, #HLc, Hp, Hf, %hf⟩
  imod (authHistLb_of_reqLogLb γR Γ.kv L ⊤ (fun _ _ => CoPset.mem_full)) $$ Hkv HL with #Hlb
  have h1 := aaN_mask
  iunfold aaInv at Hi
  iinv Hi with >Hb Hclose
  icases Hb with ⟨%hs, %H, %k', Hv, Hg, Hbr⟩
  ihave %Hag := ghostVar_agree γp _ _ _ _ $$ Hg Hp
  obtain ⟨hk', hH'⟩ := Prod.mk.inj Hag
  subst k' H
  icases Hbr with (%Hhs | ⟨%s, %Lc', -, -, -, Hf'⟩)
  rotate_left
  · iexfalso; iapply aaTok_excl γf $$ Hf Hf'
  subst Hhs
  ihave %Hpl := authHistView_prefix Γ.kv _ _ $$ [Hv Hlb]
  · iframe Hv Hlb
  have heq : admStates Γ.kv L = admStates Γ.kv Lc :=
    prefix_antisymm' Hpl (admStates_prefix Γ.kv Lc L hpre)
  imod Hclose $$ [Hv Hg] with -
  · inext; iexists _, _, k; iframe Hv Hg; ileft; ipureintro; rfl
  imodintro
  unfold aaSess aaInv
  iframe Hi Hkv HLc Hp Hf
  ipureintro
  exact ⟨hf, srvAuthAtLog_of_admStates Γ.kv L Lc heq⟩

/-- **A refused principal's put does not succeed** (its check, `writeCheckedD` at `Lc`, refuted). -/
theorem aaSess_write_refused [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (γp γf : GName) (k : Nat) (Lc : List EntryModel) (P : Option GoString) (o : OpFull)
    (hs : ∀ st, aaFits (aaV k) st → aaShut P st) :
    ⊢ aaSess (GF := GF) Γ γR γp γf k Lc -∗ writeCheckedD eps Γ γR P (irrPut o) Lc ={⊤}=∗ False := by
  iintro Hs Hw
  iunfold writeCheckedD at Hw
  icases Hw with ⟨%mid, %hm, %L, -, #HL, -, %Hp⟩
  obtain ⟨hpre, hu, hg⟩ := Hp
  ihave %hf : ⌜aaFits (aaV k) (kvAuth Γ.kv Lc)⌝ $$ [Hs]
  · iunfold aaSess at Hs; icases Hs with ⟨-, -, -, -, -, %h⟩; ipureintro; exact h.1
  imod (aaSess_fixed Γ γR γp γf k Lc L hpre) $$ Hs HL with ⟨-, %hka⟩
  exfalso
  apply aaShut_put P _ hm o (hs _ hf) hu
  rw [← hka]
  exact grantedAt_kvGranted hg

/-- **A refused principal's linearizable read does not succeed** (its check, `readCheckedD` at `Lc`, refuted). -/
theorem aaSess_read_refused [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (γp γf : GName) (k : Nat) (Lc : List EntryModel) (P : Option GoString) (o : OpFull)
    (hs : ∀ st, aaFits (aaV k) st → aaShut P st) :
    ⊢ aaSess (GF := GF) Γ γR γp γf k Lc -∗ readCheckedD eps Γ γR P Lc o ={⊤}=∗ False := by
  iintro Hs Hr
  iunfold readCheckedD at Hr
  icases Hr with ⟨%mid, %info, %m, %L, -, %Hp, #HL, -⟩
  obtain ⟨-, user, e, rv, hu, hpre, -, hperm⟩ := Hp
  ihave %hf : ⌜aaFits (aaV k) (kvAuth Γ.kv Lc)⌝ $$ [Hs]
  · iunfold aaSess at Hs; icases Hs with ⟨-, -, -, -, -, %h⟩; ipureintro; exact h.1
  imod (aaSess_fixed Γ γR γp γf k Lc L hpre) $$ Hs HL with ⟨-, %hka⟩
  exfalso
  apply aaShut_read P _ user rv o.key e .read (hs _ hf) hu
  rw [← hka]
  exact hperm

/-- **`err` does not say its request was refused for lack of permission** (`aaPermitted`'s check): as an `EtcdError`, its
description is not `ErrPermissionDenied`'s, nor, for a client with no credentials (`anon`), `ErrUserEmpty`'s. -/
def aaNotRefused (anon : Bool) (err : GoInterface) : Prop :=
  ∀ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError,
    err = interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x →
    x.desc' ≠ go_etcd_io.etcd.cache.v3.permissionDeniedDesc ∧
      (anon = true → x.desc' ≠ go_etcd_io.etcd.cache.v3.userEmptyDesc)

theorem aaNotRefused_nil (anon : Bool) : aaNotRefused anon GoInterface.nil := by
  intro x h
  simp only [interface.mkOk] at h
  cases h

/-- **Between requests auth is not on at a log past `Lc` if it is off at `Lc`.** -/
theorem aaSess_authOn (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) (k : Nat) (Lc : List EntryModel)
    (h : (kvAuth Γ.kv Lc).enabled = false) :
    ⊢ aaSess (GF := GF) Γ γR γp γf k Lc -∗ authOnD Γ γR Lc ={⊤}=∗ False := by
  iintro Hs Ha
  iunfold authOnD at Ha
  icases Ha with ⟨%L, #HL, %hL⟩
  imod (aaSess_fixed Γ γR γp γf k Lc L hL.1) $$ Hs HL with ⟨-, %hka⟩
  have h2 := hL.2
  rw [hka, h] at h2
  cases h2

/-- **A permitted principal's probe is not refused for lack of permission** (the reason a refusal gives, `refusalWhyD` at
`Lc`, refuted: between requests every requested log past `Lc` has `Lc`'s auth state, which permits it). -/
theorem aaSess_not_refusedWhy (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) (k : Nat) (Lc : List EntryModel)
    (anon : Bool) (P : Option GoString) (ps : List apply.Perm3) (d : GoString) (hps : ∀ p ∈ ps, aaProbe p)
    (ho : ∀ st, aaFits (aaV k) st → aaOpen anon P st) :
    ⊢ aaSess (GF := GF) Γ γR γp γf k Lc -∗ refusalWhyD Γ γR P Lc ps d ={⊤}=∗
      aaSess Γ γR γp γf k Lc ∗ ⌜d ≠ go_etcd_io.etcd.cache.v3.permissionDeniedDesc ∧
        (anon = true → d ≠ go_etcd_io.etcd.cache.v3.userEmptyDesc)⌝ := by
  iintro Hs #Hw
  ihave %hf : ⌜aaFits (aaV k) (kvAuth Γ.kv Lc)⌝ $$ [Hs]
  · iunfold aaSess at Hs; icases Hs with ⟨-, -, -, -, -, %h⟩; ipureintro; exact h.1
  iunfold refusalWhyD at Hw
  icases Hw with ⟨#H1, #H2⟩
  by_cases hd : d = go_etcd_io.etcd.cache.v3.permissionDeniedDesc
  · ispecialize H1 $$ %hd
    icases H1 with ⟨#Hon, #Hden⟩
    rcases ho _ hf with hen | ⟨-, user, u, hP, hu, hcov⟩
    · imod (aaSess_authOn Γ γR γp γf k Lc hen) $$ Hs Hon with %h
      exact h.elim
    · ihave H := permDeniedD_absurd Γ γR P Lc ps (kvAuth Γ.kv Lc)
        (fun user' h' => by
          obtain rfl : user = user' := Option.some.inj (hP.symm.trans h')
          exact ⟨u, hu, fun p hp => hcov p (hps p hp)⟩) $$ Hden
      icases H with ⟨%Lu, %Lp, #HLu, #HLp, %h⟩
      imod (aaSess_fixed Γ γR γp γf k Lc Lu h.1) $$ Hs HLu with ⟨Hs, %e1⟩
      imod (aaSess_fixed Γ γR γp γf k Lc Lp h.2.1) $$ Hs HLp with ⟨Hs, %e2⟩
      exact absurd ⟨e1, e2⟩ h.2.2
  · by_cases he : anon = true ∧ d = go_etcd_io.etcd.cache.v3.userEmptyDesc
    · ispecialize H2 $$ %he.2
      rcases ho _ hf with hen | ⟨ha, -⟩
      · imod (aaSess_authOn Γ γR γp γf k Lc hen) $$ Hs H2 with %h
        exact h.elim
      · rw [he.1] at ha; cases ha
    · imodintro
      iframe Hs
      ipureintro
      exact ⟨hd, fun ha h => he ⟨ha, h⟩⟩

/-- **A permitted principal's probe does not fail with an error that says it was refused for lack of permission**
(`refusedD` at `Lc`, `KV_PutOn_dist`'s and `KV_GetOn_dist`'s error arm). -/
theorem aaSess_not_refused (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) (k : Nat) (Lc : List EntryModel)
    (anon : Bool) (P : Option GoString) (ps : List apply.Perm3) (err : GoInterface) (hps : ∀ p ∈ ps, aaProbe p)
    (ho : ∀ st, aaFits (aaV k) st → aaOpen anon P st) :
    ⊢ aaSess (GF := GF) Γ γR γp γf k Lc -∗ refusedD Γ γR P Lc ps err ={⊤}=∗
      aaSess Γ γR γp γf k Lc ∗ ⌜aaNotRefused anon err⌝ := by
  iintro Hs #Hr
  by_cases hx : ∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError,
      err = interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x
  · obtain ⟨x, hx⟩ := hx
    iunfold refusedD at Hr
    ihave #Hw := Hr $$ %x %hx
    imod (aaSess_not_refusedWhy Γ γR γp γf k Lc anon P ps x.desc' hps ho) $$ Hs Hw with ⟨Hs, %h⟩
    imodintro
    iframe Hs
    ipureintro
    intro y hy
    rw [hx] at hy
    simp only [interface.mkOk] at hy
    injection hy with hy
    injection hy with _ hy
    obtain rfl : x = y := etcdError_intoVal_inj (GF := GF) (hlc := HasLC.hasLC) hy
    exact h
  · imodintro
    iframe Hs
    ipureintro
    intro x h
    exact absurd ⟨x, h⟩ hx

/-- **After `w`'s password change, no login of `w` with a password that does not collide with the new one was good
at a log extending the session's** (`loginFreshV`, what `clientv3.New`'s success gives, refuted): between requests
the auth state is the session's, where auth is on and `w`'s stored bytes are a hash of the new password. -/
theorem aaSess_oldpw_refused (Γ : DistView) (γR : ServerRaftNames) (γp γf : GName) (Lc : List EntryModel)
    (p : GoString) (hγR : γR.raft.log = Γ.kv.rlog) (hn : bcrypt.NoCollision p go!"w-pw2") :
    ⊢ aaSess (GF := GF) Γ γR γp γf 16 Lc -∗ authon.loginFreshV Γ Lc go!"w" p ={⊤}=∗ False := by
  iintro Hs HF
  ihave %hf : ⌜aaFits (aaV 16) (kvAuth Γ.kv Lc) ∧ aaPwFits 16 (kvAuth Γ.kv Lc)⌝ $$ [Hs]
  · iunfold aaSess at Hs; icases Hs with ⟨-, -, -, -, -, %h⟩; ipureintro; exact h
  icases (authon.loginFreshV_refused Γ Lc go!"w" p go!"w-pw2" hn) $$ HF with ⟨%L, %hpre, #HL, %hno⟩
  imod (aaSess_fixed Γ γR γp γf 16 Lc L hpre) $$ Hs [HL] with ⟨-, %hka⟩
  · iunfold srvReqLogLb; rw [hγR]; iexact HL
  exfalso
  apply hno
  rw [hka]
  exact ⟨hf.1.1.1, hf.2.2 rfl⟩

/-- **The KV state's invariant**, from the orchestrator's half. -/
theorem aaKV_alloc (Γ : DistView) (σ0 : KVState) :
    ⊢ etcdKV (GF := GF) Γ.kv σ0 ={⊤}=∗ aaKV Γ := by
  iintro H
  iunfold aaKV
  iapply inv_alloc aaKN ⊤ iprop(∃ σ : KVState, etcdKV Γ.kv σ)
  inext; iexists σ0; iexact H

/-- **Every write's update, offered from the KV state's invariant** (its result nothing). -/
theorem aaKV_writeAuD (Γ : DistView) (P : Option GoString) (op : KVOp) (L₀ : List EntryModel) :
    ⊢ aaKV (GF := GF) Γ -∗ writeAuD Γ.kv P op L₀ (fun _ => iprop(True)) := by
  iintro #Hi
  unfold writeAuD kvAu1G
  imodintro
  iauintro
  unfold atomic_acc
  have h1 := aaKN_mask
  iunfold aaKV at Hi
  iinv Hi with >Hb Hclose
  icases Hb with ⟨%σ, Hkv⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑aaKN
    from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hkv
  isplit
  · iintro Hkv
    imod Hclose2 with -
    imod Hclose $$ [Hkv] with -
    · inext; iexists σ; iexact Hkv
    imodintro; iempintro
  · iintro ⟨Hkv, -, -⟩
    imod Hclose2 with -
    imod Hclose $$ [Hkv] with -
    · inext; iexists _; iexact Hkv
    imodintro; itrivial

end defs

end etcd_dist_client
end EtcdGrove
end Perennial
