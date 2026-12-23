/- Link the proxy's request converters to the actual client option and operation builders. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.DelRequestToOp
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.PutRequestToOp
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.WithIgnoreLease
public import Proof.go_etcd_io.etcd.client.v3.WithIgnoreValue
public import Proof.go_etcd_io.etcd.client.v3.WithLease
public import Proof.go_etcd_io.etcd.client.v3.WithPrevKV
public import Proof.go_etcd_io.etcd.client.v3.WithRange

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.RangeRequestToOp
public import Proof.go_etcd_io.etcd.client.v3.WithRev
public import Proof.go_etcd_io.etcd.client.v3.WithLimit
public import Proof.go_etcd_io.etcd.client.v3.WithSortRes
public import Proof.go_etcd_io.etcd.client.v3.WithMaxCreateRev
public import Proof.go_etcd_io.etcd.client.v3.WithMinCreateRev
public import Proof.go_etcd_io.etcd.client.v3.WithMaxModRev
public import Proof.go_etcd_io.etcd.client.v3.WithMinModRev
public import Proof.go_etcd_io.etcd.client.v3.WithCountOnly
public import Proof.go_etcd_io.etcd.client.v3.WithKeysOnly
public import Proof.go_etcd_io.etcd.client.v3.WithSerializable

@[expose] public section
namespace Perennial.EtcdGrove.grpcproxy
open Iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

theorem wp_DelRequestToOp : DelRequestToOp.spec (GF := GF) (hG := hG) :=
  DelRequestToOp.wp_proof WithRange.wp_proof WithPrevKV.wp_proof client.v3.wp_OpDelete

theorem wp_PutRequestToOp : PutRequestToOp.spec (GF := GF) (hG := hG) :=
  PutRequestToOp.wp_proof WithLease.wp_proof WithIgnoreValue.wp_proof WithIgnoreLease.wp_proof
    WithPrevKV.wp_proof client.v3.wp_OpPut

theorem wp_RangeRequestToOp : RangeRequestToOp.spec (GF := GF) (hG := hG) :=
  RangeRequestToOp.wp_proof WithRange.wp_proof WithRev.wp_proof WithLimit.wp_proof
    WithSort.wp_proofRes WithMaxCreateRev.wp_proof WithMinCreateRev.wp_proof
    WithMaxModRev.wp_proof WithMinModRev.wp_proof WithCountOnly.wp_proof
    WithKeysOnly.wp_proof WithSerializable.wp_proof client.v3.wp_NewOp

end Perennial.EtcdGrove.grpcproxy
