/-
Lean-first (no Rocq counterpart).

# k8setcd3: the store's values under `/registry/` (k8s-dist K8-12)

`regP` (the prefix the store owns in a shared KV) and `valsOkP` (`valsOk` restricted to keys under it), moved
here from the dist's `StoreInv.lean`, unchanged, so that the driver's `call.spec` can take them as its list
premise (`kvKeysShortP regP σ ∧ valsOkP σ` instead of the whole state's `kvKeysShort σ ∧ valsOk σ`: on a shared
KV other users' keys and values are anything). `valsOk_P`: the in-process store's `valsOk` gives it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Inv
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.ListDefsP

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open k8s

/-- The prefix the store owns in the shared KV. -/
abbrev regP : GoString := go!"/registry/"

section pure
variable [GooseExts]

/-- **The workload's values, under `/registry/`** (`valsOk` restricted to the owned prefix). -/
def valsOkP (σ : KVState) : Prop :=
  ∀ r ≤ σ.rev, ∀ v ∈ (σ.at r).kvs, regP <+: v.key →
    ∀ d, driverCodec.dec v.value = some d → d.1.val.length ≤ 2 ^ 20

/-- The whole state's values give those under `/registry/` (the in-process store's). -/
theorem valsOk_P {σ : KVState} (h : valsOk σ) : valsOkP σ :=
  fun r hr v hv _ => h r hr v hv

end pure

end k8s_etcd3
end EtcdGrove
end Perennial
