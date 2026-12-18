/-
The trust boundary: `probing.NewProber` (`github.com/xiang90/probing` is names-only).

(etcd-grove#94 batch S, 2026-12-16) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `probing.NewProber.implOk`, of that body, and
`probing.NewProber.wp_proof` is a theorem from it. The `Remove`/`RemoveAll` of the returned `*prober`, which its post
claims (`probing.proberOk`), are pinned the same way (`prober.Remove.impl`, `prober.RemoveAll.impl`). No witness:
the post claims those two opaque bodies return (`notes/axiom-review/pinS-http.md`).
-/
module

public import Spec.github_com.xiang90.probing.NewProber

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `probing.NewProber.spec` (`Spec/github_com/xiang90/probing/NewProber.lean`) of a body `impl` in place of the
table entry. -/
abbrev probing.NewProber.implSpec (impl : val) : Prop :=
  ∀ (rt : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ probing.rtProbeOk rt }}
    (App (Val impl) (Val #rt))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.prober.ty) #l);
      probing.proberOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.prober.ty) #l) }}

include sem in
/-- **Trust boundary** (etcd-grove#94 batch S, 2026-12-16: of the `opaque` body `NewProber.impl`, to which the
package's `Assumptions` pin the table entry, and with `methods (ptr prober) "Remove"`/`"RemoveAll"` pinned to
`prober.Remove.impl`/`prober.RemoveAll.impl`; until then the axiom `probing.NewProber.wp_proof` over the entry;
rafthttp stage 6c, D39, the user's choice: the prober an axiom):
`probing.NewProber(tr)` (`prober.go`) allocates a `*prober` (an empty map of targets, its mutex,
the round tripper kept for the probes) and returns it as a `Prober`, without a goroutine. Its
`RemoveAll()` takes the mutex, stops every target's ticker goroutine (closing its stop channel)
and empties the map: it returns, touching nothing the proofs track. (D43 M5a, 2026-10-26, the
user's decision: restated with `Remove(id)`, which takes the mutex and, for a known target, closes
its stop channel and deletes it, else returns `ErrNotFound`: it returns some error, touching
nothing the proofs track.) (etcd-grove#94 prober, 2026-12-18, coordinator-E 7844330556) Of a round tripper
`probing.rtProbeOk` admits (an `*http.Transport` etcd built), which the prober keeps as its `p.tr` (`prober.go:36`):
the post's `probing.newProberRet p rt`, the round tripper's contract inside `proberOk`
(`notes/axiom-review/prober-roundtripper.md`). -/
axiom probing.NewProber.implOk [_root_.Perennial.github_com.xiang90.probing.Assumptions] :
    probing.NewProber.implSpec (GF := GF) (hG := hG) _root_.Perennial.github_com.xiang90.probing.NewProber.impl

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.probing.Assumptions]

/-- `probing.NewProber.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem probing.NewProber.wp_proof : probing.NewProber.spec (GF := GF) (hG := hG) := by
  unfold probing.NewProber.spec
  simp only [func_unfold]
  exact probing.NewProber.implOk

end link

end EtcdGrove
end Perennial
