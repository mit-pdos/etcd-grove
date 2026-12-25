/-
`parseIP(s)` (`net/ip.go:538`, go1.27.3) of a canonical dotted IPv4 address: some 16 bytes, valid. (real start-up,
2026-12-24)
-/
module

public import Net.Proof.net.Base
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

/-- See the file header. -/
abbrev parseIP.spec : Prop :=
  ∀ (s : GoString), EtcdGrove.netutil.ipv4Host s →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net }}
    (App (Val (@! net.parseIP)) (Val #s))
  {{ (x : GoArray w8 16), RET (PairV #x #true); True }}

end spec

end net
end Perennial
