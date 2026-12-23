/- Lean-first (no Rocq counterpart).

**A stream's read, seen in the shared KV's history** (#101 item 7, `checkStream`): the view's range-stream
content (`etcdRangeStreamDnV`) gives the read's log as the KV model of a lower bound `A` of the cluster's
requested-entry log (`γk.rlog`). With the KV invariant (`kvInv`: the clients' state is the model of that log,
`γk.rlog = γ.raft.log`), the shared invariant's state then is `kvStateOf M` for an `M` the read's log is a
prefix of (`kv_rlogLb_at`), and its changes are a lower bound of the history (`kvPfx_seenLog`), from which a
later read (`kvPfx_readAuH`) learns that its state extends them.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.StreamCmp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CompactWorkDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver etcd_dist

section seen
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The clients' state extends a model of a lower bound of the requested-entry log** (`kv_revLbZ_leM`'s
form): with the KV invariant, the state is `kvStateOf M` for an `M` that `kvModel γk A` is a prefix of. -/
theorem kv_rlogLb_at (γ : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvN ⊆ E)
    (A : List EntryModel) (σ : KVState) :
    ⊢ kvInv (GF := GF) γ γk -∗ monoListLbOwn γk.rlog A -∗ etcdKV γk σ ={E}=∗
      etcdKV γk σ ∗ ⌜∃ (M : mvcc.Log) (lt : LeaseTable), σ = kvStateOf M lt ∧ kvModel γk A <+: M⌝ := by
  iintro #Hinv #H0 Hc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub_of hE
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  iunfold etcdKV at Hc
  ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
  have hrl := Hok.2.2.2.2.2.2.1
  iunfold srvRLog at HL
  ihave #H0' : monoListLbOwn γ.raft.log A $$ []
  · iExactEq H0; rw [hrl]
  ihave %Hp := mono_list_auth_lb_valid γ.raft.log _ L A $$ HL H0'
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iunfold srvRLog; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  iunfold etcdKV
  iframe Hc
  ipureintro
  exact ⟨kvModel γk L, kvLeases γk L, Hag.symm, kvModel_prefix _ _ _ Hp.2⟩

/-- **A stream's read, in the shared history** (see the file header; `kvPfx_seen`'s form): a lower bound `l` of
the history, the changes of a state `σn` from the start that is `kvStateOf M` with `kvModel γk A` a prefix of `M`. -/
theorem kvPfx_seenLog [go_etcd_io.raft.v3.Assumptions] (γk : KVNames) (p : GoString) (γ : GName)
    (okp : mvcc.Change → Prop) (γh : GName) (σ₀ : KVState) (γr : ServerRaftNames) (A : List EntryModel) :
    ⊢ kvPfxH (GF := GF) (Gg := hG.goose_globalGS) γk p γ okp γh σ₀ -∗ kvInv γr γk -∗
      monoListLbOwn γk.rlog A ={⊤}=∗
      ∃ l : List (List mvcc.Change), monoListLbOwn γh l ∗
        ⌜∃ (σn : KVState) (M : mvcc.Log) (lt : LeaseTable), σn.changes = l ∧ KVExt σ₀ σn ∧
          σn = kvStateOf M lt ∧ kvModel γk A <+: M⌝ := by
  iintro #Hpfx #Hkv #Hlb
  iunfold kvPfxH at Hpfx
  icases Hpfx with ⟨%ps, %qs, %i, %ok, -, #Hsh⟩
  iunfold kvPfxInv at Hsh
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ, Hσ, Hviews, Hqs, Hh, %Hσok⟩
  have hE : (↑kvN : CoPset) ⊆ ⊤ \ ↑kvShareN := by
    intro x hx
    rw [Std.LawfulSet.mem_diff]
    refine ⟨CoPset.mem_full, fun h => ?_⟩
    have h2 := client.kvClientN_mask x (nclose_subseteq client.kvClientN "share" x h)
    rw [Std.LawfulSet.mem_diff] at h2
    exact h2.2 hx
  imod (kv_rlogLb_at γr γk (⊤ \ ↑kvShareN) hE A σ) $$ Hkv Hlb Hσ with ⟨Hσ, %Hn⟩
  ihave #Hl := monoListLbOwn_get γh 1 σ.changes $$ Hh
  imod Hcloses $$ [Hσ Hviews Hqs Hh] with -
  · inext; iexists σ; iframe Hσ Hviews Hqs Hh; ipureintro; exact Hσok
  imodintro
  iexists σ.changes
  iframe Hl
  ipureintro
  obtain ⟨M, lt, hM, hA⟩ := Hn
  exact ⟨σ, M, lt, rfl, Hσok.1, hM, hA⟩

end seen

section readau
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **compact's read update from a lower bound `l0` of the history** (`cwReadAu` without a fired key): the state's
changes extend `l0`, and it extends the start's. -/
theorem cwReadAuL (γk : KVNames) (γ γF γh : GName) (σ₀ : KVState) (l0 : List (List mvcc.Change)) :
    kvPfxH (GF := GF) γk compactPfx γ cwOk γh σ₀ ∗ cwInv γ γF ∗ monoListLbOwn γh l0 ⊢
      kvReadAu γk (fun σ => iprop(⌜l0 <+: σ.changes ∧ KVExt σ₀ σ⌝)) := by
  iintro ⟨#Hp, #Hi, #Hl0⟩
  iunfold cwInv at Hi
  iapply (kvPfx_readAuH γk compactPfx γ cwOk γh σ₀ "cw" (by decide) (cwW γF) l0
    (fun σ => iprop(⌜l0 <+: σ.changes ∧ KVExt σ₀ σ⌝)))
  isplitr
  · iexact Hp
  isplitr
  · iexact Hi
  isplitr
  · iexact Hl0
  iintro !> %σ %Hh _Hlb HW
  imodintro
  iframe HW
  iintro !>
  ipureintro
  exact ⟨Hh.1, Hh.2.1⟩

end readau

end etcd_dist_client
end EtcdGrove
end Perennial
