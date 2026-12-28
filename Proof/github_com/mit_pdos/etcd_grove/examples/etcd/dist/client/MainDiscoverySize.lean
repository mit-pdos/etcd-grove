/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/MainDiscoverySize.lean`. Lean-first (no Rocq counterpart).

A deployment that is not well formed, or has no discovery service, ends the program at once; else the client of the discovery service's
members (`newClient`; its error ends the program), and the loop: each round one put (`wp_cliPut_at`), at the share's persistent update.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MainDiscoverySize
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.WellFormed
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment__DiscoveryService
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment__Endpoints
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVCallsDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Shares
public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Spec.strconv.Itoa
public import Perennial.Spec.context.Background
public import Perennial.Spec.time.Sleep
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The size's put fits a request. -/
theorem discSize_sizes {d : Deployment} (Hd : d.WellFormed) :
    opSizeOk (opPutModel (discSizeKey d.token) (discSizeVal d) []) := by
  have ht : d.token.length ≤ 255 := by
    obtain ⟨⟨t, he, hw⟩, -⟩ := Hd
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hw
    rw [← he.2.1]; exact h
  refine opSizeOk_opPutModel (K := 300) (E := 0) (V := 66) (optsKeep_nil _ _ _) ?_ (fmtInt_length_le _ _) (by decide)
  unfold discSizeKey
  simp only [List.length_append]
  have h1 : (go!"/_etcd/registry/" : GoString).length = 16 := by decide
  have h2 : (go!"/_config/size" : GoString).length = 13 := by decide
  omega

set_option maxHeartbeats 1600000 in
theorem MainDiscoverySize.wp_proof
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_DS : Deployment.DiscoveryService.spec (GF := GF) (hG := hG))
    (wp_Ep : Deployment.Endpoints.spec (GF := GF) (hG := hG))
    (wp_newClient : newClient.spec (GF := GF) (hG := hG))
    (wp_key : discoverySizeKey.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG))
    (wp_KV_Put : kv.Put.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG)) :
    MainDiscoverySize.spec (GF := GF) (hG := hG) := by
  intro v d Hfips hV Htb hAs
  wp_start as ⟨Hlt, #Hrepr, Hsh⟩
  ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pdep : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment $$ []
  · iPkgInit
  ihave #Pconv : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (wp_WellFormed v d Hfips) $$ [] as %err %Herr
  · iframe #
  cases err with
  | ok ei => wp_auto; iapply HΦ; iframe Hlt
  | nil =>
  have Hd : d.WellFormed := Herr rfl
  ihave ⟨#Hds, -⟩ := deploymentRepr_discovery v d $$ Hrepr
  ihave %Hdl := ownSlice_len _ _ _ $$ Hds
  have hdl := Hdl.1
  rw [List.length_map] at hdl
  ihave #Hmem : v.Members' ↦*□ d.members.map Member.val $$ []
  · iunfold deploymentRepr at Hrepr
    icases Hrepr with ⟨#Hm, -⟩
    iexact Hm
  ihave %Htok : ⌜v.Token' = d.token⌝ $$ []
  · iunfold deploymentRepr at Hrepr
    icases Hrepr with ⟨-, %Ht, -⟩
    ipureintro; exact Ht
  ihave %Hml := ownSlice_len _ _ _ $$ Hmem
  have hml := Hml.1
  rw [List.length_map] at hml
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ; iframe Hlt
  have Hdisc : d.discovery ≠ [] := by
    intro h
    rw [h, List.length_nil] at hdl
    word
  ihave Hsh' := Hsh $$ []
  · ipureintro; exact ⟨Hd, Hdisc⟩
  iunfold discSizeShare at Hsh'
  icases Hsh' with ⟨%Γ, #Hview, #Hau⟩
  have hDS : d.discoveryService.WellFormed := ⟨(Hd.2 Hdisc).1, fun h => absurd rfl h⟩
  (try wp_auto)
  -- the client of the discovery service's members
  wp_apply (wp_DS v d) $$ [] as %v' #Hrepr'
  · iframe #
  (try wp_auto)
  wp_apply (wp_Ep v' d.discoveryService) $$ [] as %eps ⟨Heps, -⟩
  · iframe #
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Heps with #Heps
  have hplain : plainEndpoints (d.discovery.map Member.client) := members_plain hDS
  imodintro
  wp_apply (wp_newClient eps (d.discovery.map Member.client) (Classical.choice hV) Htb hplain) $$ [$Hlt]
    as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, -, #Hnp, -⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; iframe Hlt
  subst Hcerr
  ihave #Hcore := isNewClient_close cl _ (Classical.choice hV) $$ Hnc
  ihave ⟨%api, #Hkc⟩ := kvCallsAt_of_new cl (d.discovery.map Member.client) (Classical.choice hV) Γ $$ []
  · iframe #
    try iexact Hview
  ihave #HcliKV := kvCallsAt_kv cl api Γ $$ Hkc
  ihave #Hnil := optsAt_nil (GF := GF)
  (try wp_auto)
  -- the loop
  ihave IP : ("Hlt" ∷ levelTok 0 : IProp GF) $$ [Hlt]
  · simp only [named]; iexact Hlt
  wp_for IP
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %pctx %pcd %pcancel ⟨#Hpcancel, #Hpctx, #Hpce, -⟩
  (try wp_auto)
  rw [Htok]
  wp_apply (wp_key d.token) as %k %Hk
  (try wp_auto)
  wp_apply (wp_Itoa _) as %s %Hs
  have hlen : v.Members'.len = W64 d.members.length := by word
  rw [hlen] at Hs
  replace Hs : s = discSizeVal d := Hs
  subst Hk Hs
  (try wp_auto)
  wp_apply (wp_cliPut_at wp_KV_Put cl api Γ pctx pcd (discSizeKey d.token) (discSizeVal d) (fun _ => iprop(True))
      (discSize_sizes Hd)) $$ [Hlt] as %presp %perr ⟨Hlt, Hput⟩
  · iframe Hlt
    iframe #
  (try wp_auto)
  wp_apply Hpcancel
  (try wp_auto)
  icases Hput with (⟨%Hperr, -⟩ | %Hpfail)
  · subst Hperr
    (try wp_auto)
    wp_for_post
    wp_apply wp_Close as %ce -
    · iframe #
    (try wp_auto)
    iapply HΦ; iframe Hlt
  · obtain ⟨Hperr, -⟩ := Hpfail
    cases perr with
    | nil => exact absurd rfl Hperr
    | ok ei => ?_
    (try wp_auto)
    wp_apply wp_Sleep
    (try wp_auto)
    wp_for_post
    iframe

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
