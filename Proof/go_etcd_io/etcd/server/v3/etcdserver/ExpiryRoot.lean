/- The expiry worker uses the server's own simple-token store. No statement
about a token remaining valid until the proposal is required. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RootAuth
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__revokeExpiredLeases

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem srvExpirySupport_on (hWR : auth.authStore.WithRoot.specOn (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γa : auth.AuthNames)
    (ha : E.authMode = .on γa) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      srvAuthAt s E ∗ (∃ st : Loc, srvAuthStoreAddr s ↦□ auth.authIface st ∗
        auth.rootStore st γa ∗ auth.rootSource γa.tok) ∗
      (□ ∀ id, depositAU ρ.kv id) ⊢ □ srvExpirySupport s E ρ := by
  iintro ⟨#Hpkg, #Hauth, ⟨%st, #Hfield, #Hstore, #Hsource⟩, #Hau⟩
  ihave ⟨%v, #Hv, #HAS⟩ := srvAuthAt_isAuthStore s E $$ Hauth
  icombine Hfield Hv gives %he
  subst he
  ihave #Hen := apply.isAuthStore_isAuthEnabled $$ HAS
  rw [ha]
  iintro !>
  iunfold srvExpirySupport
  iright; iframe Hau
  iexists st; iframe Hfield
  iintro !> %ctx %cd #Hctx #Hbg #Hinner
  iunfold srvRootCall
  iintro !> %Φ !> HRD HΦ
  iapply hWR st γa E.RD ctx cd $$ [HRD] [HΦ]
  · iframe #; iframe HRD
  inext
  iintro %out ⟨HRD, #Hc', Hout⟩
  ihave #Hcp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave ⟨%tok, Hctx'⟩ : ∃ tok, auth.rootCtx out cd tok $$ [Hout]
  · icases Hout with (%he | ⟨%pre, %hpre, #Hch⟩)
    · subst he; iexists none
      iapply auth.rootCtx_bg out cd; iframe #
    · iexists some (auth.simpleTok pre (W64 0))
      iapply auth.rootCtx_of_child ctx out cd _ ⟨pre, W64 0, rfl, hpre⟩; iframe #
  iunfold auth.rootCtx at Hctx'
  icases Hctx' with ⟨Hc, Hl, Hs, Ht, -⟩
  iapply HΦ $$ %out [HRD Hc Hl Hs Ht]
  iframe

theorem srvExpiryReady_of_root (hWR : auth.authStore.WithRoot.specOn (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γa : auth.AuthNames)
    (ha : E.authMode = .on γa) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      srvRootAuth s γa ∗
      (□ (⌜ρ.kv.au = true⌝ -∗ ⌜ρ.kv.lm = .revocable⌝ -∗ ∀ id, depositAU ρ.kv id)) ⊢
    srvExpiryReady s E ρ := by
  iintro ⟨#Hpkg, #Hroot, #Hau⟩
  iunfold srvExpiryReady
  iintro !> %hm #Hauth
  cases hon : ρ.kv.au with
  | false => iunfold srvExpirySupport; ileft; ipureintro; exact hon
  | true =>
    ihave #Hex := srvExpirySupport_on hWR s E ρ γa ha $$ []
    · iunfold srvRootAuth at Hroot
      iframe Hpkg Hauth Hroot
      iintro !>; iapply Hau $$ %rfl %hm
    iexact Hex

end Perennial.EtcdGrove
