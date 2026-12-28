/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Client__getToken.lean` (the auth plan's C1, 2026-10-28;
until then an axiom, the trust boundary of the client's auth part; `notes/c1-plan.md`). Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__getToken
public import Spec.go_etcd_io.etcd.client.v3.authClient__Authenticate
public import Spec.go_etcd_io.etcd.client.v3.credentials.perRPCCredentialBundle__UpdateAuthToken
public import Spec.errors.IsStatusErr
public import Proof.go_etcd_io.etcd.client.v3.InvLessor
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Init
public import Proof.go_etcd_io.etcd.client.v3.AuthIface
public import Proof.go_etcd_io.etcd.client.v3.AuthMsgCodec
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `getToken`'s registration of `Authenticate`, whichever fact is asked for: the reply gives a token meeting `P`, and
the fact, which `ErrAuthNotEnabled` gives too; an error has none of `authnNeverDescs`. -/
theorem getToken_reg (c : Loc) (eps : List GoString) (P : GoString → IProp GF) (Fo : _root_.Option (IProp GF))
    (u pw : GoString) :
    authTokReg eps u pw P ∗ tokFactPre c eps P Fo ∗
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"Username" c ↦□ u ∗
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"Password" c ↦□ pw ⊢
    ∃ (Spec : GrpcSpecMd (GF := GF) pbAuthenticateRequestU pbAuthenticateResponse) (Q Ψe : GoString → IProp GF),
      isGrpcRpcsMd eps authnMethod Spec ∗ □ ▷ (∀ md, Spec md (u, pw) Q Ψe) ∗
      □ (∀ t, Q t -∗ □ P t ∗ tokFact Fo) ∗
      □ (Ψe go_etcd_io.etcd.cache.v3.authNotEnabledDesc -∗ tokFact Fo) ∗
      □ (∀ d, Ψe d -∗ ⌜d ∉ authnNeverDescs⌝) := by
  iintro ⟨#Hreg, #Hf, #Hu, #Hpw⟩
  cases Fo with
  | none =>
    iunfold authTokReg at Hreg
    icases Hreg with ⟨%Spec, #Hrpc, #Hspec⟩
    iexists Spec, (fun (t : (pbAuthenticateResponse (GF := GF)).M) => iprop(□ P t)),
      (fun d => iprop(⌜d ∉ authnNeverDescs⌝))
    unfold tokFact
    iframe Hrpc Hspec
    isplitl []
    · iintro !> %t #H; iframe H
    isplitl []
    · iintro !> -; itrivial
    · iintro !> %d %h; ipureintro; exact h
  | some F =>
    iunfold tokFactPre at Hf
    icases Hf with ⟨%u', %pw', #Hu', #Hpw', -, -, #Hreg'⟩
    ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ Hu Hu'
    ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ Hpw Hpw'
    subst h1 h2
    iunfold authTokRegF at Hreg'
    icases Hreg' with ⟨%Spec, #Hrpc, #Hspec⟩
    iexists Spec, (fun (t : (pbAuthenticateResponse (GF := GF)).M) => iprop(□ P t ∗ □ F)),
      (fun d => iprop(⌜d ∉ authnNeverDescs⌝ ∗ (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗ □ F)))
    unfold tokFact
    iframe Hrpc Hspec
    isplitl []
    · iintro !> %t ⟨#H1, #H2⟩; iframe #
    isplitl []
    · iintro !> ⟨-, H⟩; iapply H; ipureintro; rfl
    · iintro !> %d ⟨%h, -⟩; ipureintro; exact h

theorem Client.getToken.wp_proofF
    (wp_Authenticate : authClient.Authenticate.spec (GF := GF) (hG := hG))
    (wp_UpdateAuthToken : credentials.perRPCCredentialBundle.UpdateAuthToken.spec (GF := GF) (hG := hG))
    (wp_Is : errors.IsStatusErr.spec (GF := GF) (hG := hG)) :
    Client.getToken.specF (GF := GF) (hG := hG) := by
  intro c conn eps ctx cd P Fo
  wp_start as ⟨Hlt, #Hrc, #Hready, Hconn, #Hctx, #Hfact⟩
  iunfold retryClientOk at Hrc
  icases Hrc with ⟨%Hcn, #Hlg, %tok, %atb, #Htok, #Hatb, %Htokatb, -⟩
  iunfold clientReadyP at Hready
  icases Hready with ⟨%api, #Hauth, #HapiS, #Hca⟩
  iunfold clientAuthAt at Hca
  icases Hca with ⟨%u, %pw, %tok', %atb', #Hu, #Hpw, #Htok', #Hatb', #Hbun, #Htokp, #Hreg⟩
  ihave %Heq1 := typedPointsto_agree_wand _ _ _ _ _ $$ Htok Htok'
  ihave %Heq2 := typedPointsto_agree_wand _ _ _ _ _ $$ Hatb Hatb'
  subst Heq1 Heq2
  -- the fact asked for: a client with a user name, a password and no token
  ihave %Hcred : ⌜Fo.isSome = true → u ≠ [] ∧ pw ≠ [] ∧ tok = []⌝ $$ []
  · cases Fo with
    | none => ipureintro; intro h; simp at h
    | some F =>
      ihave #Hf' := Hfact
      iunfold tokFactPre at Hf'
      icases Hf' with ⟨%u', %pw', #Hu', #Hpw', #Ht', %hne, -⟩
      ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ Hu Hu'
      ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ Hpw Hpw'
      ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ Htok Ht'
      subst h1 h2 h3
      ipureintro; intro _; exact ⟨hne.1, hne.2, rfl⟩
  have Hnf : ∀ Q : Prop, (Fo.isSome = true → False) → (⊢ (⌜Q⌝ : IProp GF) -∗ tokFact Fo) := by
    intro Q h
    cases Fo with
    | none => unfold tokFact; iintro -; itrivial
    | some F => exact (h rfl).elim
  ihave #Hpe : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Hpr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave ⟨%xan, #Han, %hxan⟩ := errAuthNotEnabled_of_init $$ Hpr
  -- (#45) the target's description, which `errors.Is` takes
  ihave #Htdxan : (∃ m', go_etcd_io.etcd.cache.v3.descIs (GF := GF)
      (interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #xan) m') $$ []
  · iexists _; iapply go_etcd_io.etcd.cache.v3.descIs_etcdError
  wp_auto_lc 1
  imod lc_fupd_elim_later $$ Hlc1 Hconn with #Hconn
  wp_if_destruct
  rotate_left
  · -- a token: set without a call
    icases Hbun with (%Hn | #Hb)
    · exact absurd Hn (Htokatb Hif)
    ihave #Hb' := Hb
    iunfold tokenBundleInv at Hb'
    icases Hb' with ⟨%b, %rc, %Hab, -, -⟩
    subst Hab
    wp_auto
    wp_apply wp_UpdateAuthToken b P tok $$ [Hb Htokp]
    · iframe Hb Htokp
    iapply HΦ
    iframe Hlt
    isplitl
    · iapply clientErrOk_nil
    isplitl
    · iintro !> -; ipureintro; rfl
    isplitl
    · iapply notRefreshDesc_nil
    iapply (Hnf _ (fun h => Hif (Hcred h).2.2))
  -- no token: a call with the user name and password, if there are both
  by_cases hu : u = []
  · rw [decide_eq_true hu]
    wp_auto
    iapply HΦ
    iframe Hlt
    isplitl
    · iapply clientErrOk_nil
    isplitl
    · iintro !> -; ipureintro; rfl
    isplitl
    · iapply notRefreshDesc_nil
    iapply (Hnf _ (fun h => (Hcred h).1 hu))
  rw [decide_eq_false hu]
  wp_auto
  by_cases hp : pw = []
  · rw [decide_eq_true hp]
    wp_auto
    iapply HΦ
    iframe Hlt
    isplitl
    · iapply clientErrOk_nil
    isplitl
    · iintro !> -; ipureintro; rfl
    isplitl
    · iapply notRefreshDesc_nil
    iapply (Hnf _ (fun h => (Hcred h).2.1 hp))
  rw [decide_eq_false hp]
  wp_auto
  icases Hreg with (%Hup | ⟨%Hatbn, #Hall, #Hreg, %Hsz⟩)
  · exfalso; rcases Hup with h | h
    · exact hu h
    · exact hp h
  icases Hbun with (%Hn | #Hb)
  · exact absurd Hn Hatbn
  ihave #Hapi := authObjAt_of api conn eps $$ [HapiS Hconn]
  · iframe #
  ihave ⟨%Spec, %Q, %Ψe, #Hrpc, #Hspec, #HQ, #HE, #HEn⟩ := getToken_reg c eps P Fo u pw $$ []
  · iframe #
  -- the context's `Err()` gives client errors (`Authenticate`'s `ContextError`): every context's
  -- does, and a quiet one's at a descriptor of its own
  ihave Hcd : iprop(|==> ∃ cd' : context.ContextDesc (IProp GF),
      ctxOk ctx cd' ∗ ctxErrClient ctx cd') $$ []
  · iunfold ctxOk at Hctx
    icases Hctx with ⟨(#Hic | #Hq | #He), #Ho⟩
    · imodintro
      iexists cd
      isplitr
      · iapply ctxOk_of_isContext; iframe Hic Ho
      iunfold client.ctxErrClientAll at Hall
      iapply Hall; iexact Hic
    · iapply quiet_ctx EtcdGrove.rpctypesEtcdError_asTarget ctx; iframe Hq Ho
    · -- a context whose `Err()` follows Go's contract with client errors (`ctxErrs`)
      imodintro
      iexists cd
      isplitr
      · iapply ctxOk_of_errs; iframe He Ho
      rw [ctxErrClient_eq_errs]; iunfold ctxErrs at He; icases He with ⟨-, #He, -, -⟩; iexact He
  imod Hcd with ⟨%cd', #Hok', #Hce⟩
  wp_apply wp_Authenticate api eps ctx cd' u pw Spec
      Q Ψe $$ [Hlt]
    as %resp %err ⟨Hlt, Hres⟩
  · iframe #
    iframe Hlt
    ipureintro; exact Hsz
  ihave #Hb' := Hb
  iunfold tokenBundleInv at Hb'
  icases Hb' with ⟨%b, %rc, %Hab, -, -⟩
  subst Hab
  -- with a user name, `nil` never comes from here
  ihave #Hun : iprop(□ (structFieldRef go_etcd_io.etcd.client.v3.Client go!"Username" c ↦□
      ([] : GoString) -∗ ⌜False⌝)) $$ []
  · iintro !> Hu'
    ihave %Heq := typedPointsto_agree_wand _ _ _ _ _ $$ Hu Hu'
    exact absurd Heq hu
  iunfold authnApiOut at Hres
  icases Hres with (⟨%Herr, %t, Hrecv, Hq⟩ | ⟨%Herr, #Hse, #Hcl, %d, #Hd, #Hlaw, Ho⟩)
  · -- a token: stored
    subst Herr
    ihave ⟨#Hq, #Hft⟩ := HQ $$ %t Hq
    imod pbAuthenticateResponse_recv_view (GF := GF) resp t $$ Hrecv with ⟨%Hrn, Htk⟩
    ihave #Htk' : iprop(structFieldRef etcdserverpb.AuthenticateResponse go!"Token" resp ↦□
        (show GoString from t))
      $$ [Htk]
    · iexact Htk
    wp_auto
    wp_apply wp_UpdateAuthToken b P t $$ [Hb Hq]
    · iframe Hb
      iright; iexact Hq
    iapply HΦ
    iframe Hlt
    isplitl
    · iapply clientErrOk_nil
    isplitl
    · iintro !> -; ipureintro; rfl
    isplitl
    · iapply notRefreshDesc_nil
    iintro -; iexact Hft
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      wp_apply (wp_Is (GoInterface.ok ei) _ (some (d, xan.desc')) (Or.inl ⟨xan, rfl⟩)) $$ [$Hpe $Hse $Htdxan]
        as %bi ⟨%Hbi, %Hbf⟩
      · iapply go_etcd_io.etcd.cache.v3.isDescs_some $$ Hd
        iapply go_etcd_io.etcd.cache.v3.descIs_etcdError
      cases bi
      · -- another error: returned
        wp_auto
        -- its description is not one `Authenticate` never answers (the registration's)
        ihave %hnv : ⌜d ∉ authnNeverDescs⌝ $$ [Ho]
        · by_cases hd : d ∈ authnNeverDescs
          · iapply HEn
            iapply Ho
            ipureintro; exact List.mem_cons_of_mem _ hd
          · ipureintro; exact hd
        iapply HΦ
        iframe Hlt
        isplitl
        · unfold clientErrOk
          iframe #
          ipureintro; intro _; exact Hce'
        isplitl
        · iintro !> Hu'
          ihave %Hf := Hun $$ Hu'
          exact Hf.elim
        isplitl
        · -- not `ErrAuthNotEnabled`: `errors.Is` compares its value first
          unfold notRefreshDesc
          iintro -
          iexists d
          iframe Hd
          have hdir : d ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc → d ∉ directDescs := by
            intro hd h
            rcases List.mem_cons.1 h with h | h
            · exact hd h
            · exact hnv h
          icases Hlaw with (%hd | #Hlaw)
          · ipureintro; exact hdir hd
          by_cases hd : d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc
          · subst hd
            iunfold etcdErrorVarLaw at Hlaw
            ihave #Hv := errAuthNotEnabledIs_of_init $$ Hpr
            ihave #Hx := Hlaw $$ %_ Hv
            ihave %He := typedPointsto_agree_wand _ _ _ _ _ $$ Hx Han
            exact absurd He (Hbf rfl)
          · ipureintro; exact hdir hd
        iintro %h
        exact absurd h (by simp)
      · -- auth is off: no token
        wp_auto
        wp_apply wp_UpdateAuthToken b P [] $$ [Hb]
        · iframe Hb
          ileft; ipureintro; rfl
        iapply HΦ
        iframe Hlt
        isplitl []
        · iapply clientErrOk_nil
        isplitl []
        · iintro !> -; ipureintro; rfl
        isplitl []
        · iapply notRefreshDesc_nil
        iintro -
        -- the description `errors.Is` found is `ErrAuthNotEnabled`'s
        ihave %hdx : ⌜d = xan.desc'⌝ $$ []
        · rcases (Hbi rfl).1 _ _ rfl with h | h
          · rw [h]
            iapply go_etcd_io.etcd.cache.v3.descIs_etcdError_eq $$ Hd
          · ipureintro; exact h
        have hd : d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc := hdx.trans hxan
        subst hd
        iapply HE
        iapply Ho
        ipureintro; exact List.mem_cons_self ..

/-- `getToken`, no fact asked for (`Client.getToken.specF`). -/
theorem Client.getToken.wp_proof
    (wp_Authenticate : authClient.Authenticate.spec (GF := GF) (hG := hG))
    (wp_UpdateAuthToken : credentials.perRPCCredentialBundle.UpdateAuthToken.spec (GF := GF) (hG := hG))
    (wp_Is : errors.IsStatusErr.spec (GF := GF) (hG := hG)) :
    Client.getToken.spec (GF := GF) (hG := hG) := by
  intro c conn eps ctx cd
  iintro %Φ ⟨#Hg, Hlt, #Hrc, #Hready, Hconn, #Hctx⟩ HΦ
  iunfold clientReady at Hready
  icases Hready with ⟨%api, %P, #Hauth, #HapiS, #Hca, -⟩
  iapply (Client.getToken.wp_proofF wp_Authenticate wp_UpdateAuthToken wp_Is c conn eps ctx cd P none)
    $$ [Hlt Hconn]
  · iframe Hg Hlt Hrc Hconn Hctx
    isplitl
    · unfold clientReadyP
      iexists api
      iframe #
    · unfold tokFactPre; itrivial
  inext
  iintro %err ⟨Hlt, #H1, #H2, #H3, -⟩
  iapply HΦ
  iframe Hlt H1 H2 H3

end proof

end EtcdGrove
end Perennial
