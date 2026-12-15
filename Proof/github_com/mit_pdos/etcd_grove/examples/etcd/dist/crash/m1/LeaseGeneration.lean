/- A revocable lease claim is spent once per member, even across crashes.
The member's registration and its authority survive. The live thread
carries a half share of the claim counter. The crash handler alone holds
the token to recover the row. Each advancement keeps a receipt for the
committed prefix in the member's floor registry, so a crash during a
later startup cannot invalidate the support for the last spent claim. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataFloorDefs

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist.Skel backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

def spN : Namespace := nroot .@ "lease_spender"

/-- The row and its durable support. An unspent row needs no committed index. -/
def spSaved (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) (f : Nat) : IProp GF :=
  iprop(spRow k id a f ∗ (⌜f = 0⌝ ∨ ∃ (P : List EntryModel) (old : GName),
    srvRLogLb γ P ∗ floorMem reg old ∗ monoNatLbOwn old P.length ∗ ⌜f = uint.nat (kvClaim k P)⌝))

def spBody (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg live stop : GName) : IProp GF :=
  iprop((∃ f, spSaved γ k id a reg f ∗ ghostVar live (1 : Qp).half f) ∨ crashed ∗ token stop)

instance spBody_timeless (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg live stop : GName) :
    Timeless (spBody (GF := GF) γ k id a reg live stop) := by
  unfold spBody spSaved spRow floorMem; infer_instance

def spLive (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) (f : Nat) : IProp GF :=
  iprop(∃ live stop, inv spN (spBody γ k id a reg live stop) ∗ ghostVar live (1 : Qp).half f)

/-- The membership and log origin used by the promotion callback survive
a change of backend. -/
def spenderRowOk (reg : GName) (row : Option (w64 → GName → Nat → IProp GF)) (r : ReadNames) : Prop :=
  r.raft.ai0 = W64 0 ∧
  row = if r.kv.lm = .revocable then some (fun id a f => spLive r.raft r.kv id a reg f) else none

def spCrash (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) : IProp GF :=
  iprop(∃ live stop, inv spN (spBody γ k id a reg live stop) ∗ token stop)

theorem spSaved_alloc (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) (f : Nat) :
    spSaved (GF := GF) γ k id a reg f ⊢ |={⊤}=> spLive γ k id a reg f ∗ spCrash γ k id a reg := by
  iintro Hs
  imod ghostVar_alloc (GF := GF) f with ⟨%live, Hlive⟩
  icases (ghostVar_split_half live 1 f).1 $$ Hlive with ⟨H1, H2⟩
  imod token_alloc (GF := GF) with ⟨%stop, Hstop⟩
  imod inv_alloc spN ⊤ (spBody γ k id a reg live stop) $$ [Hs H1] with #Hi
  · inext; iunfold spBody; ileft; iexists f; iframe Hs H1
  imodintro
  isplitl [H2]
  · iunfold spLive; iexists live, stop; iframe Hi H2
  · iunfold spCrash; iexists live, stop; iframe Hi Hstop

/-- The member relinquishes the registration right on its first boot. -/
theorem spLive_register [go.Semantics] [go_etcd_io.raft.v3.Assumptions]
    (γ : ServerRaftNames) (k : KVNames) (id : w64) (reg : GName) (h : k.lm = .revocable) :
    kvInv (GF := GF) γ k ∗ spRight k id ⊢ |={⊤}=> ∃ a, spLive γ k id a reg 0 ∗ spCrash γ k id a reg := by
  iintro ⟨#Hi, Hr⟩
  imod kvInv_spRegister γ k id ⊤ (fun _ _ => CoPset.mem_full) h $$ Hi Hr with ⟨%a, Hr⟩
  imod spSaved_alloc γ k id a reg 0 $$ [Hr] with H
  · iunfold spSaved; iframe Hr; ileft; ipureintro; rfl
  imodintro; iexists a; iexact H

theorem spCrash_take (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) :
    spCrash (GF := GF) γ k id a reg ∗ crashed ⊢ |={⊤}=> ∃ f, spSaved γ k id a reg f := by
  unfold spCrash
  iintro ⟨⟨%live, %stop, #Hi, Hstop⟩, #Hc⟩
  iinv Hi with >Hb Hclose
  iunfold spBody at Hb
  icases Hb with (⟨%f, Hs, -⟩ | ⟨-, Hstop'⟩)
  · imod Hclose $$ [Hstop] with -
    · inext; iunfold spBody; iright; iframe Hc Hstop
    imodintro; iexists f; iexact Hs
  · iexfalso; iapply token_exclusive $$ Hstop Hstop'

/-- Transfer the row to the next generation under the old crash token. -/
theorem spCrash_move [GoLocalContext] (G : GooseGlobalGS HasLC.hasLC GF) (L L' : GooseLocalGS GF)
    (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    spCrash (hG := ⟨G, Robust.atCtxD L⟩) γ k id a reg ∗ crashed (hC := (Robust.atCtxD L).goose_crashGS) ⊢ |={⊤}=>
      ∃ f, spSaved (hG := ⟨G, Robust.atCtxD L'⟩) γ k id a reg f := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  exact spCrash_take (GF := GF) (hG := ⟨G, Robust.atCtxD L⟩) γ k id a reg


/- A member registers once, even if it crashes during startup. Its crash
handler recovers the last spent claim and the witness for the corresponding
durable prefix. Only the generation holding the run half can spend again. -/
def spenderRest (γ : ServerRaftNames) (k : KVNames) (id : w64) (reg : GName) : IProp GF :=
  if k.lm = .revocable then
    iprop(spRight k id ∨ ∃ (a : GName) (f : Nat), spSaved γ k id a reg f)
  else iprop(True)

def spenderRun (γ : ServerRaftNames) (k : KVNames) (id : w64) (reg : GName) : IProp GF :=
  if k.lm = .revocable then iprop(∃ (a : GName) (f : Nat), spLive γ k id a reg f)
  else iprop(True)

def spenderStop (γ : ServerRaftNames) (k : KVNames) (id : w64) (reg : GName) : IProp GF :=
  if k.lm = .revocable then iprop(∃ a : GName, spCrash γ k id a reg)
  else iprop(True)

theorem spenderRest_first (γ : ServerRaftNames) (k : KVNames) (id : w64) (reg : GName) :
    spRight (GF := GF) k id ⊢ spenderRest γ k id reg := by
  unfold spenderRest
  iintro Hr
  split
  · ileft; iexact Hr
  itrivial

theorem spenderRest_open [go.Semantics] [go_etcd_io.raft.v3.Assumptions]
    (γ : ServerRaftNames) (k : KVNames) (id : w64) (reg : GName) :
    kvInv (GF := GF) γ k ∗ spenderRest γ k id reg ⊢ |={⊤}=>
      spenderRun γ k id reg ∗ spenderStop γ k id reg := by
  by_cases h : k.lm = .revocable <;> simp only [spenderRest, spenderRun, spenderStop, h, ↓reduceIte]
  · iintro ⟨#Hkv, (Hright | ⟨%a, %f, Hsaved⟩)⟩
    · imod spLive_register γ k id reg h $$ [$Hkv $Hright] with ⟨%a, Hrun, Hstop⟩
      imodintro; isplitl [Hrun]
      · iexists a, 0; iexact Hrun
      iexists a; iexact Hstop
    imod spSaved_alloc γ k id a reg f $$ Hsaved with ⟨Hrun, Hstop⟩
    imodintro; isplitl [Hrun]
    · iexists a, f; iexact Hrun
    iexists a; iexact Hstop
  iintro -; imodintro; isplitr <;> itrivial

theorem spenderRest_crash [GoLocalContext] (G : GooseGlobalGS HasLC.hasLC GF) (L L' : GooseLocalGS GF)
    (γ : ServerRaftNames) (k : KVNames) (id : w64) (reg : GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    spenderStop (hG := ⟨G, Robust.atCtxD L⟩) γ k id reg ∗ crashed (hC := (Robust.atCtxD L).goose_crashGS) ⊢ |={⊤}=>
      spenderRest (hG := ⟨G, Robust.atCtxD L'⟩) γ k id reg := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  by_cases h : k.lm = .revocable <;> simp only [spenderRest, spenderStop, h, ↓reduceIte]
  · iintro ⟨⟨%a, Hstop⟩, #Hcr⟩
    imod spCrash_move G L L' γ k id a reg $$ [$Hstop $Hcr] with ⟨%f, Hsaved⟩
    imodintro; iright; iexists a, f; iexact Hsaved
  iintro -; imodintro; itrivial
end Perennial.EtcdGrove
