module
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.NewKvProxy

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

theorem NewKvProxy.wp_proof : NewKvProxy.spec (GF := GF) (hG := hG) := by
  intro c kv n P Q
  wp_start as ⟨#Hkv, #Hn, HP, Hcall⟩
  wp_auto
  wp_apply +noauto Hcall $$ [$HP] as %cache HQ
  wp_pures
  wp_alloc p as Hp
  ihave %hn := typedPointsto_not_null _ _ _ $$ Hp
  iStructNamed Hp
  ipersist kv
  ipersist cache
  wp_auto
  wp_apply (chan.wp_make1 (V := Unit)) as %ch %γ ⟨#Hch, -, Hown⟩
  wp_bind (App (Val #(functions go.close [_])) _)
  iapply chan.wp_close (V := Unit) ch γ $$ Hch
  iintro -
  unfold closeAu
  iapply ncfupd_of_fupd
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists ChanState.Idle
  iframe Hown
  iintro Hclosed
  imod Hmask
  imodintro
  wp_auto
  iapply HΦ
  isplitl [HQ]
  · iexists cache
    iframe HQ
    iunfold proxyFields
    iexists p
    iframe kv cache
    ipureintro; exact ⟨rfl, hn⟩
  iexists γ
  iframe Hch Hclosed

end Perennial.EtcdGrove.grpcproxy
