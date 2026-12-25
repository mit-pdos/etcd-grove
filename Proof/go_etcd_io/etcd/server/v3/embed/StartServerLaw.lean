/-
**`embed.startServer.law` holds** (`StartServer.lean`; p2-su-start, 2026-12-24; Lean-first, no Rocq counterpart): `StartEtcd`'s statements from
`NewServer` to `e.Server.Start()`, over the contracts of the two calls.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__CorruptionChecker

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver (EtcdServer)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.startServer.law_holds (wp_CorruptionChecker : EtcdServer.CorruptionChecker.spec (GF := GF) (hG := hG)) :
    embed.startServer.law (GF := GF) (hG := hG) := by
  intro Er G U rb mb cfg res0 res1 eP errP mi srvcfg e rest peers clients sctxs m γl Φ hrb hEr hcap hrest hStart
  iintro ⟨#Hpkg, #Hfg, HN, He, ⟨%err0, Herr⟩, Hmi, Hsc, ⟨%r0, Hr0⟩, ⟨%r1, Hr1⟩, Hown⟩ HΦ
  iunfold embed.ownNewEtcd at Hown
  icases Hown with ⟨Hpeers, Hclients, Hsctxs, Hm, Hserver, Herrc⟩
  simp only [named]
  unfold embed.startServer
  wp_auto
  iunfold embed.newServerOk at HN
  wp_apply HN as %srv %err Hres
  icases Hres with (⟨%Hn, He', Htok⟩ | ⟨%Hn, Htok, HG⟩)
  · subst Hn
    ihave %hne := hEr err $$ He'
    cases err with
    | nil => exact absurd rfl hne
    | ok ei => ?_
    wp_auto
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ
    unfold embed.ownNewEtcd
    simp only [named]
    iframe
  subst Hn
  icases HΦ with ⟨-, HΦ⟩
  wp_auto
  wp_apply wp_map_len $$ Hm as Hm
  wp_apply chan.wp_make2 (V := GoInterface) (peers.len + clients.len + W64 2 * W64 (GMap.size m)) $$ [] as %errc %γc ⟨#Hch, -, Hoc⟩
  · ipureintro; exact hcap
  iapply fupd_wp
  imod embed.isErrc_init errc γc γl (if peers.len + clients.len + W64 2 * W64 (GMap.size m) = W64 0 then ChanState.Idle else ChanState.Buffered []) ?_ $$ [Hoc] with ⟨%γ, %hγ, #Herrch, Hsend⟩
  · intro d h; split at h <;> cases h
  · iframe Hch Hoc
  imodintro
  rw [hrest]
  have hrow : ((⌜rb = false⌝ ∗ G srv) ∨ srvInitCheckOk srv (G srv)) ⊢ |={⊤}=> G srv := by
    iintro (⟨-, H⟩ | H)
    · imodintro; iexact H
    iunfold srvInitCheckOk at H
    icases H with ⟨%cc, %R, -, -, HR, H⟩
    iapply H $$ HR
  by_cases hck : mb = false
  · subst hck
    iapply fupd_wp
    imod hrow $$ HG with HG
    imodintro
    wp_auto
    wp_apply hStart srv $$ [$Hpkg $HG $Htok] as HU
    iapply HΦ $$ %srv %errc %γ
    unfold embed.ownNewEtcd
    simp only [named]
    iframe HU Herrch Hsend
    iframe
    ipureintro; exact hγ.2
  obtain rfl : mb = true := by simpa using hck
  obtain rfl := hrb rfl
  icases HG with (⟨%h, -⟩ | HG)
  · cases h
  iunfold isFeatureGate at Hfg
  icases Hfg with ⟨%fi, %K, %hfi, ⟨%hK, -⟩, #Hen, -⟩
  wp_auto
  rw [hfi]
  try wp_auto
  wp_apply Hen $$ [] as %b -
  · ipureintro; exact hK _ (by simp [serverFeatures])
  cases b
  · iapply fupd_wp
    imod hrow $$ [HG] with HG
    · iright; iexact HG
    imodintro
    wp_auto
    wp_apply hStart srv $$ [$Hpkg $HG $Htok] as HU
    iapply HΦ $$ %srv %errc %γ
    unfold embed.ownNewEtcd
    simp only [named]
    iframe HU Herrch Hsend
    iframe
    ipureintro; exact hγ.2
  iunfold srvInitCheckOk at HG
  icases HG with ⟨%cc, %R, #Hcc, #Hict, HR, HG⟩
  wp_auto
  wp_apply wp_CorruptionChecker srv (GoInterface.ok cc) $$ []
  · iexact Hcc
  try wp_auto
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, Htf⟩
  wp_apply Hict $$ [$H0 $HR] as %err ⟨%hn, H0, HR⟩
  subst hn
  ihave Htok := (threadTok_level0 (GF := GF)).2 $$ [$H0 $Htf]
  iapply fupd_wp
  imod HG $$ HR with HG
  imodintro
  wp_auto
  wp_apply hStart srv $$ [$Hpkg $HG $Htok] as HU
  iapply HΦ $$ %srv %errc %γ
  unfold embed.ownNewEtcd
  simp only [named]
  iframe HU Herrch Hsend
  iframe
  ipureintro; exact hγ.2

end proof

end EtcdGrove
end Perennial
