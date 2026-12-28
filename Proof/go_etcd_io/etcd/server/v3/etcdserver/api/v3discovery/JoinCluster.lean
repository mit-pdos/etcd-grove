/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/JoinCluster.lean` over `JoinCluster`
(`discovery.go`). Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.JoinCluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.newDiscovery
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__joinCluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.discovery__close
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Error

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [cl_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]

theorem JoinCluster.wp_proof (wp_newD : newDiscovery.spec (GF := GF) (hG := hG))
    (wp_join : discovery.joinCluster.spec (GF := GF) (hG := hG))
    (wp_close : discovery.close.spec (GF := GF) (hG := hG))
    (wp_String : EtcdGrove.zap.String.spec (GF := GF) (hG := hG))
    (wp_Error : EtcdGrove.zap.Error.spec (GF := GF) (hG := hG))
    (wp_LInfo : EtcdGrove.zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_LError : EtcdGrove.zap.Logger.Error.spec (GF := GF) (hG := hG)) :
    JoinCluster.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX _ lg dc dq dqs dqa C au eps V P id γ dup size config Hoff htok hcon
  unfold discTextOk at htok hcon
  wp_start as ⟨Hlt, #Hlg0, Hdc, Hcok, #Hserv, #Hlaw, #Hreads, #Hputs⟩
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_newD lg dc dq dqs dqa C au eps V P id γ dup Hoff $$ [Hlt Hdc Hcok] as %d %err ⟨Hlt, Hcok, Hd⟩
  · iframe Hlt Hdc Hcok
    iframe #
  icases Hd with (⟨%He, Hd, Hback⟩ | ⟨%Hne, Hdc⟩)
  rotate_left
  · cases err with
    | nil => exact absurd rfl Hne.1
    | ok ei =>
    try wp_auto
    iapply HΦ
    iframe Hlt Hdc Hcok
    iright
    isplitr
    · ipureintro; exact Hne.1
    · iintro %h; exact absurd h Hne.2
  subst He
  try wp_auto
  wp_apply wp_join d dc dq _ _ id γ dup size config htok hcon $$ [Hlt Hd] as %s %err ⟨Hlt, Hd, Hres⟩
  · iframe Hlt Hd
    iframe #
  iunfold ownDisc at Hd
  icases Hd with ⟨%lg1, %cl, %clk, %n0, Hd⟩
  iNamed Hd
  try wp_auto
  cases err with
  | nil =>
    try wp_auto
    wp_apply wp_String as %f1 -
    try wp_auto
    wp_apply wp_slice_literal (l := [f1])
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    try wp_auto
    wp_apply wp_LInfo lg1 _ _ $$ []
    · iframe #
    try wp_auto
    wp_apply wp_close d dc dq C.ConfigSpec'.RequestTimeout' C.Token' id γ dup $$ [Hret Htmo] as %cerr Hd
    · iunfold ownDisc
      iexists lg1, cl, clk, n0
      iframe
      iframe #
    try wp_auto
    iunfold ownDisc at Hd
    icases Hd with ⟨%lg2, %cl2, %clk2, %n2, -, -, -, -, -, -, -, Htmo, -⟩
    ihave Hdc := Hback $$ Htmo
    iapply HΦ
    iframe Hlt Hdc Hcok
    icases Hres with (H | #H)
    · ileft; iexact H
    · ihave %h := errReadable_ne _ $$ H
      exact absurd rfl h
  | ok ei =>
    try wp_auto
    wp_apply wp_String as %f1 -
    try wp_auto
    wp_apply wp_Error as %f2 -
    try wp_auto
    wp_apply wp_slice_literal (l := [f1, f2])
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    try wp_auto
    wp_apply wp_LError lg1 _ _ $$ []
    · iframe #
    try wp_auto
    wp_apply wp_close d dc dq C.ConfigSpec'.RequestTimeout' C.Token' id γ dup $$ [Hret Htmo] as %cerr Hd
    · iunfold ownDisc
      iexists lg1, cl, clk, n0
      iframe
      iframe #
    try wp_auto
    iunfold ownDisc at Hd
    icases Hd with ⟨%lg2, %cl2, %clk2, %n2, -, -, -, -, -, -, -, Htmo, -⟩
    ihave Hdc := Hback $$ Htmo
    iapply HΦ
    iframe Hlt Hdc Hcok
    icases Hres with (H | #H)
    · ileft; iexact H
    · iright
      isplitr
      · iapply errReadable_ne; iexact H
      · iintro -; iexact H

end proof

end v3discovery
end EtcdGrove
end Perennial
