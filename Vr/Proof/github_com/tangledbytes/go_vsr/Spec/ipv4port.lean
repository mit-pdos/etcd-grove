/- Lean-first (no Rocq counterpart).

Cross-package specs of `pkg/ipv4port`: an `IPv4Port` value's string (`ipOwn`), a parse
(`ipParsed`: `FromHostPort`'s result, `fhp` of `Proof/ipv4port/Model.lean`), the parsed configured
addresses (`ipCfg`: a go-vsr address of the deployment, `VsrWire.addrs`, which parses back to
itself), `FromHostPort` on any string (`spec_gen`) and on a configured address (`spec`),
`FromAddrString`, `String`, `Less` on two parses, and `ByLess` as a `sort.Interface` (`sort.Sort`
in `client.New`, `replica.New`, the driver's `replicaID`) on the members (`VsrWire.members`): `Less`
is a strict total order on them (`lessAddr`, `Proof/ipv4port/Rank.lean`), so on them it is the order
of their ranks (`rank`: the number of members below), and `ByLess` sorts by rank (`rankLt`), a strict
weak order on every value; `sort.Sort` gives back the members sorted by rank, which is the one such
list (`ipv4port.rank_sorted`).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.pkg.ipv4port.Base
public import Vr.Proof.github_com.tangledbytes.go_vsr.Wire.Addrs
public import Vr.Proof.github_com.tangledbytes.go_vsr.Proof.ipv4port.Model
public import Perennial.Proof.sort.SorterBasics
public import Perennial.Proof.slices.SortBasics

@[expose] public section

noncomputable section

namespace Perennial.github_com.tangledbytes.go_vsr.pkg

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The rank of a string among the members: how many members are below it in `Less`'s order
(`lessAddr`). A member's rank is its position among the members sorted. -/
def ipv4port.rank [VsrWire.Cfg] (s : GoString) : Nat :=
  VsrWire.members.countP (fun m => ipv4port.lessAddr m s)

/-- The order `ByLess` sorts the members by: their ranks. -/
def ipv4port.rankLt [GooseExts] [VsrWire.Cfg] (a b : ipv4port.IPv4Port) : Prop :=
  ipv4port.rank a.str' < ipv4port.rank b.str'

/-- The `IPv4Port` value `v`'s `String()` is `s`. -/
def ipv4port.ipOwn [GooseExts] (v : ipv4port.IPv4Port) (s : GoString) : Prop := v.str' = s

section parsed
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : ipv4port.Assumptions]

/-- `v` is `FromHostPort(a)`'s result on a string it parses (`fhp a = some (o, p)`): its string is
the parse's rendering, its port `p`, its IP field the 16-byte form of the octets `o` (readable for
good: what `Less` reads). Persistent. -/
def ipv4port.ipParsed (v : ipv4port.IPv4Port) (a : GoString) : IProp GF :=
  iprop(∃ (o : List w8) (p : Nat), ⌜ipv4port.fhp a = some (o, p) ∧ v.str' = ipv4port.render o p ∧
    sint.Z v.Second' = (p : Int)⌝ ∗ v.First' ↦*□ ipv4port.ipBytes o)

instance ipv4port.ipParsed_persistent (v : ipv4port.IPv4Port) (a : GoString) :
    Persistent (ipv4port.ipParsed (GF := GF) (hG := hG) v a) := by
  unfold ipv4port.ipParsed; infer_instance

end parsed

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : ipv4port.Assumptions] [vsrCfg : VsrWire.Cfg]

/-- The body of `ipCfg` (the package's: callers use `ipCfg` and its laws). -/
def ipv4port.ipCfgDef (v : ipv4port.IPv4Port) (a : GoString) : IProp GF :=
  iprop(⌜a ∈ VsrWire.addrs ∧ v.str' = a⌝ ∗ ipv4port.ipParsed v a)

/-- `v` is the parse of the configured address `a` (`FromHostPort`'s result): its string is `a`,
and its IP bytes are readable (what `Less` reads). Persistent.
-- sealed: the package's choice -/
@[irreducible] def ipv4port.ipCfg (v : ipv4port.IPv4Port) (a : GoString) : IProp GF :=
  ipv4port.ipCfgDef v a

instance ipv4port.ipCfg_persistent (v : ipv4port.IPv4Port) (a : GoString) :
    Persistent (ipv4port.ipCfg (GF := GF) (hG := hG) v a) := by
  rw [show ipv4port.ipCfg v a = ipv4port.ipCfgDef v a by with_unfolding_all rfl]
  unfold ipv4port.ipCfgDef; infer_instance
instance ipv4port.ipCfg_timeless (v : ipv4port.IPv4Port) (a : GoString) :
    Timeless (ipv4port.ipCfg (GF := GF) (hG := hG) v a) := by
  rw [show ipv4port.ipCfg v a = ipv4port.ipCfgDef v a by with_unfolding_all rfl]
  unfold ipv4port.ipCfgDef ipv4port.ipParsed; infer_instance

/-- A parsed configured address has its string, and is configured. -/
theorem ipv4port.ipCfg_str (v : ipv4port.IPv4Port) (a : GoString) :
    ipv4port.ipCfg (GF := GF) (hG := hG) v a ⊢ ⌜ipv4port.ipOwn v a ∧ a ∈ VsrWire.addrs⌝ := by
  rw [show ipv4port.ipCfg v a = ipv4port.ipCfgDef v a by with_unfolding_all rfl]
  unfold ipv4port.ipCfgDef
  iintro ⟨%h, -⟩
  ipureintro
  exact ⟨h.2, h.1⟩

/-- A slice of parsed members (the elements of a `ByLess` being sorted). -/
def ipv4port.cfgList (sl : GoSlice) (l : List ipv4port.IPv4Port) : IProp GF :=
  iprop(sl ↦* l ∗ [∗list] v ∈ l, ∃ a : GoString, ⌜a ∈ VsrWire.members⌝ ∗ ipv4port.ipCfg v a)

end defs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : ipv4port.Assumptions]

set_option goose.wp.extras true

/-- `p.FromHostPort(a)` on any string: `*p` is `a`'s parse and the error nil if it parses
(`fhp a`), else a non-nil error. -/
abbrev ipv4port.IPv4Port.FromHostPort.spec_gen : Prop :=
  ∀ (p : Loc) (v0 : ipv4port.IPv4Port) (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.ipv4port ∗
      p ↦ v0 }}
    (App (Val (p @!! go.GoType.PointerType ipv4port.IPv4Port.ty @!! go!"FromHostPort"))
      (Val #a))
  {{ (e : GoInterface), RET #e; ∃ v : ipv4port.IPv4Port, p ↦ v ∗
      match ipv4port.fhp a with
      | some _ => ⌜e = interface.nil⌝ ∗ ipv4port.ipParsed v a
      | none => ⌜e ≠ interface.nil⌝ }}

/-- `v.Less(w)` on two parses: `lessAddr`. -/
abbrev ipv4port.IPv4Port.Less.spec : Prop :=
  ∀ (v w : ipv4port.IPv4Port) (a b : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.ipv4port ∗
      ipv4port.ipParsed v a ∗ ipv4port.ipParsed w b }}
    (App (Val (v @!! ipv4port.IPv4Port.ty @!! go!"Less")) (Val #w))
  {{ RET #(ipv4port.lessAddr a b); True }}

/-- `FromAddrString(s)`: a value whose string is `s`. -/
abbrev ipv4port.FromAddrString.spec : Prop :=
  ∀ (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.ipv4port }}
    (App (Val (@! ipv4port.FromAddrString)) (Val #s))
  {{ (v : ipv4port.IPv4Port), RET #v; ⌜ipv4port.ipOwn v s⌝ }}

/-- `v.String()`: its string. -/
abbrev ipv4port.IPv4Port.String.spec : Prop :=
  ∀ (v : ipv4port.IPv4Port),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.ipv4port }}
    (App (Val (v @!! ipv4port.IPv4Port.ty @!! go!"String")) (Val #()))
  {{ RET #v.str'; True }}

/-- `p.String()` through a pointer (an addressable variable): its value's string. -/
abbrev ipv4port.IPv4Port.String_ptr.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (v : ipv4port.IPv4Port),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.ipv4port ∗
      p ↦{dq} v }}
    (App (Val (p @!! go.GoType.PointerType ipv4port.IPv4Port.ty @!! go!"String")) (Val #()))
  {{ RET #v.str'; p ↦{dq} v }}

end spec

section cfgspec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : ipv4port.Assumptions] [vsrCfg : VsrWire.Cfg]

set_option goose.wp.extras true

/-- `p.FromHostPort(a)` on a configured address `a`: no error, `*p` is `a`'s parse. -/
abbrev ipv4port.IPv4Port.FromHostPort.spec : Prop :=
  ∀ (p : Loc) (v0 : ipv4port.IPv4Port) (a : GoString), a ∈ VsrWire.addrs →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.ipv4port ∗
      p ↦ v0 }}
    (App (Val (p @!! go.GoType.PointerType ipv4port.IPv4Port.ty @!! go!"FromHostPort"))
      (Val #a))
  {{ RET #(interface.nil : GoInterface); ∃ v : ipv4port.IPv4Port, p ↦ v ∗ ipv4port.ipCfg v a }}

/-- `ByLess(sl)` as a `sort.Interface` sorts a slice of parsed members by their ranks (on the
members, `Less` is the order of their ranks): `sort.Sort` leaves a permutation, sorted by rank. -/
abbrev ipv4port.ByLess.sorter.spec : Prop :=
  ∀ (sl : GoSlice),
  isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.pkg.ipv4port ⊢
    sort.isSorter (⟨ipv4port.ByLess.ty, #sl⟩ : GoInterfaceOk) (ipv4port.cfgList sl)
      ipv4port.rankLt

end cfgspec

/-- The rank order is a strict weak order (`sort.Sort`'s premise). -/
theorem ipv4port.ByLess.swo [GooseExts] [VsrWire.Cfg] :
    slices.StrictWeakOrder ipv4port.rankLt where
  strict_weak_order_irrefl _ := by unfold ipv4port.rankLt; omega
  strict_weak_order_trans _ _ _ h1 h2 := by unfold ipv4port.rankLt at *; omega
  strict_weak_order_equiv :=
    ⟨fun _ => by unfold ipv4port.rankLt; omega, fun h => by unfold ipv4port.rankLt at *; omega,
      fun h1 h2 => by unfold ipv4port.rankLt at *; omega⟩


end Perennial.github_com.tangledbytes.go_vsr.pkg
