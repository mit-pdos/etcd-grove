/- readProxy overrides Do. The other four methods of the KV view dispatch
through the embedded KV interface and preserve the member's contracts. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.Base
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVView

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.readproxy
open Iris Iris.BI Iris.ProofMode client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy (readProxy)

variable [GooseExts] [GoGlobalContext]

abbrev readProxyIface (p : Loc) : GoInterfaceOk :=
  ⟨go.GoType.PointerType readProxy.ty, #p⟩

variable [GooseSemantics] [GooseInterp]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.Assumptions]

theorem kvViewAt_promoted (p : Loc) (direct : GoInterfaceOk)
    (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    p.[readProxy, go!"KV"] ↦□ GoInterface.ok direct ∗
    client.kvViewAt direct [] γ wl dup ∗ client.kvViewDo (readProxyIface p) [] γ wl dup ⊢
      client.kvViewAt (GF := GF) (readProxyIface p) [] γ wl dup := by
  unfold client.kvViewAt
  iintro ⟨#Hkv, ⟨#Hget, #Hput, #Hdel, -, #Htxn⟩, #Hdo⟩
  iframe Hdo
  isplitr
  · unfold kvViewGet
    iintro !> %ctx %cd %key %sl %opts %R %Q %Φ !> Hpre HΦ
    dsimp only [readProxyIface]
    rw [MethodUnfold.method_unfold (t := go.GoType.PointerType readProxy.ty) (m := go!"Get")]
    wp_auto
    iapply Hget $$ %ctx %cd %key %sl %opts %R %Q Hpre
    inext
    iexact HΦ
  isplitr
  · unfold kvViewPut
    iintro !> %ctx %cd %key %val %sl %opts %Q %Φ !> Hpre HΦ
    dsimp only [readProxyIface]
    rw [MethodUnfold.method_unfold (t := go.GoType.PointerType readProxy.ty) (m := go!"Put")]
    wp_auto
    iapply Hput $$ %ctx %cd %key %val %sl %opts %Q Hpre
    inext
    iexact HΦ
  isplitr
  · unfold kvViewDelete
    iintro !> %ctx %cd %key %sl %opts %Q %Φ !> Hpre HΦ
    dsimp only [readProxyIface]
    rw [MethodUnfold.method_unfold (t := go.GoType.PointerType readProxy.ty) (m := go!"Delete")]
    wp_auto
    iapply Hdel $$ %ctx %cd %key %sl %opts %Q Hpre
    inext
    iexact HΦ
  unfold kvViewTxn
  iintro !> %ctx %cd %Φ !> Hpre HΦ
  dsimp only [readProxyIface]
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType readProxy.ty) (m := go!"Txn")]
  wp_auto
  iapply Htxn $$ %ctx %cd Hpre
  inext
  iexact HΦ

end Perennial.EtcdGrove.readproxy
