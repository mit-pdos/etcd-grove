/-
A compactor machine's log (`Log`, `examples/k8s/compactor/export.go`) and what `CheckLog` checks of it
(K11 of `notes/k8s-dist-k11.md`, design §4.1): `LogM`, the log's model (pure values), `logAt`, a Go `Log`
value modelled by one (its samples slice read-only), and `LogOk`, the pure condition under which `CheckLog`
does not panic, on `sint` values:
- `0 ≤ s₀ ≤ s₁ ≤ … ≤ Stopped` (`MonoFrom 0`);
- `Get1 → Stopped ≤ Rev1`;
- `HasKey → ∃ c, Value = FormatInt(c, 10) ∧ (Get2 → c ≤ Rev2)`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Base
public import Proof.strconv.FormatIntDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_compactor

open Iris Iris.BI

/-- The samples from `a` on never decrease, and `s` is at least the last (`CheckLog`'s loop and its
`Stopped` check, with `last` starting at `a`). -/
def MonoFrom (a : Int) : List w64 → w64 → Prop
  | [], s => a ≤ sint.Z s
  | r :: rs, s => a ≤ sint.Z r ∧ MonoFrom (sint.Z r) rs s

/-- `MonoFrom` is upward closed in its last argument. -/
theorem MonoFrom.mono {a : Int} {ss : List w64} {s s' : w64} (h : MonoFrom a ss s)
    (hs : sint.Z s ≤ sint.Z s') : MonoFrom a ss s' := by
  induction ss generalizing a with
  | nil => simp only [MonoFrom] at h ⊢; omega
  | cons r rs ih => exact ⟨h.1, ih h.2⟩

/-- A sample at least the last one extends the samples (`Sample`'s loop). -/
theorem MonoFrom.snoc {a : Int} {ss : List w64} {r s : w64} (h : MonoFrom a ss r)
    (hs : sint.Z r ≤ sint.Z s) : MonoFrom a (ss ++ [r]) s := by
  induction ss generalizing a with
  | nil => exact ⟨h, hs⟩
  | cons x xs ih => exact ⟨h.1, ih h.2⟩

/-- **A log's model**: `Log`'s fields as pure values. -/
structure LogM where
  samples : List w64
  stopped : w64
  get1 : Bool
  rev1 : w64
  hasKey : Bool
  value : GoString
  get2 : Bool
  rev2 : w64

/-- **What `CheckLog` checks** (pure). -/
def LogOk (l : LogM) : Prop :=
  MonoFrom 0 l.samples l.stopped ∧
  (l.get1 = true → sint.Z l.stopped ≤ sint.Z l.rev1) ∧
  (l.hasKey = true → ∃ c : w64, l.value = fmtInt c (W64 10) ∧
    (l.get2 = true → sint.Z c ≤ sint.Z l.rev2))

/-- **A log's shape** (what `Sample` makes true beyond `LogOk`, for the log's encoding to fit): `samples` (`10`,
`compactor.go`) samples, the loop's fixed count, and `Value` empty unless `HasKey` (`Sample` sets it only with
`HasKey`). With `LogOk` (`Value = FormatInt c` when `HasKey`) it bounds the log's bytes
(`k8s_dist.logBytes_length_le`). -/
def LogShape (l : LogM) : Prop :=
  l.samples.length = 10 ∧ (l.hasKey = false → l.value = [])

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `Log` value modelled by `m`** (persistent): its samples slice holds `m.samples` (read-only), its other
fields are `m`'s. -/
def logAt (v : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log) (m : LogM) : IProp GF :=
  iprop(v.Samples' ↦*{DFrac.discard} m.samples ∗
    ⌜v.Stopped' = m.stopped ∧ v.Get1' = m.get1 ∧ v.Rev1' = m.rev1 ∧ v.HasKey' = m.hasKey ∧
      v.Value' = m.value ∧ v.Get2' = m.get2 ∧ v.Rev2' = m.rev2⌝)

instance logAt_persistent (v : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log) (m : LogM) :
    Persistent (logAt (GF := GF) v m) := by
  unfold logAt; infer_instance

end defs

end k8s_compactor
end EtcdGrove
end Perennial

end
