/-
**The vocabulary of `embed`'s configuration** (`server/embed/config.go`; real start-up, 2026-12-24): the strings of a
`[]url.URL` field, the values of the package variables the configuration's methods read, and what the methods need of
a URL's host. `Config` is one record (`c`, a variable: CLAUDE.md, "Records"); each spec takes `p ↦{dq} c` and the
slices it reads.

The package's initializer is not specified (it asks the kernel for the machine's default host): `embed.varsInit` is
the part of its package fact these methods need, taken by their specs; the package fact will be this and more.
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.embed
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ClusterStr
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostDefs
public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- A plain URL's string: `http://host`. -/
def embed.urlStr [GooseExts] (u : _root_.Perennial.net.url.URL) : GoString := go!"http://" ++ u.Host'

/-- **`checkHostURLs`'s condition on a URL**: scheme `http`, a host `h:p` with `h` non-empty, neither holding a `:`,
`[` or `]`. -/
def embed.hostURLOk [GooseExts] (u : _root_.Perennial.net.url.URL) : Prop :=
  u.Scheme' = go!"http" ∧ ∃ h p : GoString, u.Host' = h ++ W8 58 :: p ∧ h ≠ [] ∧
    ∀ c ∈ h ++ p, c ≠ W8 58 ∧ c ≠ W8 91 ∧ c ≠ W8 93

/-- **`checkBindURLs`'s condition on a URL**: scheme `http`, a host `h:p` with `h` a canonical dotted IPv4 address. -/
def embed.bindURLOk [GooseExts] (u : _root_.Perennial.net.url.URL) : Prop :=
  u.Scheme' = go!"http" ∧ ∃ h p : GoString, u.Host' = h ++ W8 58 :: p ∧ netutil.ipv4Host h ∧
    ∀ c ∈ h ++ p, c ≠ W8 58 ∧ c ≠ W8 91 ∧ c ≠ W8 93

/-- A dotted IPv4 address is not `localhost`. -/
theorem embed.ipv4Host_ne_localhost {h : GoString} (hh : netutil.ipv4Host h) : ¬ h = go!"localhost" := by
  rintro rfl
  rcases netutil.ipv4Host_bytes hh (W8 108) (by decide) with h | h <;> revert h <;> decide

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **What `embed`'s methods read of its package variables** (persistent; nothing writes them after the
initializer): the compactor modes and the default advertised URLs, and the machine's default host, any string and
any error (`netutil.GetDefaultHost`'s answer). -/
def embed.varsInit : IProp GF :=
  iprop(globalAddr go_etcd_io.etcd.server.v3.embed.CompactorModePeriodic ↦□ go!"periodic" ∗
    globalAddr go_etcd_io.etcd.server.v3.embed.CompactorModeRevision ↦□ go!"revision" ∗
    globalAddr go_etcd_io.etcd.server.v3.embed.DefaultInitialAdvertisePeerURLs ↦□ go!"http://localhost:2380" ∗
    globalAddr go_etcd_io.etcd.server.v3.embed.DefaultAdvertiseClientURLs ↦□ go!"http://localhost:2379" ∗
    (∃ h : GoString, globalAddr go_etcd_io.etcd.server.v3.embed.defaultHostname ↦□ h) ∗
    ∃ st : GoInterface, globalAddr go_etcd_io.etcd.server.v3.embed.defaultHostStatus ↦□ st)

instance embed.varsInit_persistent : Persistent (embed.varsInit (GF := GF)) := by
  unfold embed.varsInit; infer_instance

end defs

end EtcdGrove
end Perennial
