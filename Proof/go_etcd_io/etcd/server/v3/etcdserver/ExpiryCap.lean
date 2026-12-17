/- The client invariant survives member restarts. A new worker can use the
same revocation update after a restart, at the member's congruent KV names. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [GooseGlobalGS .hasLC GF] [GoLocalContext] [go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- Each use gives one update that requires the lease's expiry evidence at commit. -/
def authExpiryCap (au : Bool) (k : KVNames) : IProp GF :=
  iprop(□ (⌜au = true⌝ -∗ ⌜k.lm = .revocable⌝ -∗ ∀ id, depositAU k id))

instance (au : Bool) (k : KVNames) : Persistent (authExpiryCap (GF := GF) au k) := by
  unfold authExpiryCap; infer_instance

theorem authExpiryCap_congr (au : Bool) {k k' : KVNames} (h : kvCongr k k') :
    authExpiryCap (GF := GF) au k = authExpiryCap au k' := by
  obtain ⟨hst, hc0, hch, hlg, -, -, hrl, -, hlm, -, -, -, -, hlp, -, hclk, -⟩ := h
  simp only [authExpiryCap, depositAU, kvAu1G, etcdKV, expiryEvK, validUntilK, validUntilUnderK,
    promiseWitK, kvClaim, kvLeases, kvFold, realTimeLbK, hst, hc0, hch, hlg, hrl, hlm, hlp, hclk]

end Perennial.EtcdGrove
