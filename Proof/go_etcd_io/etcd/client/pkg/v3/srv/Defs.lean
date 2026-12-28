/-
The vocabulary of `client/pkg/srv` (`srv.go`; discovery through DNS SRV records, 2026-12-28; pure). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.srv.Base
public import Net.Proof.net.HostPort
public import Proof.net.url.Defs
public import Perennial.Proof.fmt.PrintDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

namespace srv
section defs
variable [GooseExts] [GoGlobalContext]

/-- `GetSRVService(service, serviceName, scheme)`: `-ssl` for `https`, then `-serviceName` if there is one. -/
def serviceF (service serviceName scheme : GoString) : GoString :=
  (if scheme = go!"https" then service ++ go!"-ssl" else service) ++
    (if serviceName = [] then [] else go!"-" ++ serviceName)

/-- `strings.TrimSuffix(target, ".")`. -/
def shortHost (target : GoString) : GoString :=
  if go!"." <:+ target then target.take (target.length - 1) else target

/-- **`s` is the entry of some SRV record in `GetCluster`'s answer** for the scheme `scheme` and the caller's name `name`:
`n=scheme://host:port`, the host a domain name without its last dot, and `n` the caller's name or a number. Which
records, and which of them is the caller's, is up to DNS. -/
def clusterEntry (scheme name s : GoString) : Prop :=
  ∃ (n target : GoString) (port : w16),
    (n = name ∨ ∃ k : w64, n = _root_.Perennial.fmt.decimal (sint.Z k)) ∧
    _root_.Perennial.net.domainName target ∧
    s = n ++ go!"=" ++ scheme ++ go!"://" ++
      _root_.Perennial.net.joinHostPortF (shortHost target) (_root_.Perennial.fmt.decimal (uint.Z port))

/-- A URL `String` prints whole (`net/url`'s spec): a scheme, and no opaque part, user, omitted host or fragment. -/
def urlShown (u : _root_.Perennial.net.url.URL) : Prop :=
  u.Scheme' ≠ [] ∧ u.Opaque' = [] ∧ u.User' = null ∧ u.OmitHost' = false ∧ u.Fragment' = []

/-- The URL `GetClient` makes of the record `r`: `scheme://target:port`. -/
def clientURL (scheme : GoString) (r : _root_.Perennial.net.SRV) : _root_.Perennial.net.url.URL :=
  { Scheme' := scheme
    Opaque' := []
    User' := null
    Host' := _root_.Perennial.net.joinHostPortF r.Target' (_root_.Perennial.fmt.decimal (uint.Z r.Port'))
    Path' := []
    Fragment' := []
    RawQuery' := []
    RawPath' := []
    RawFragment' := []
    ForceQuery' := false
    OmitHost' := false }

end defs
end srv

end EtcdGrove
end Perennial
