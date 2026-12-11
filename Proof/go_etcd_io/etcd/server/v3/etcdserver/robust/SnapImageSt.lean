/- Lean-first (no Rocq counterpart).
**A received image's state reachable and short, from the image and the KV invariant** (M6b-6 prep, issue #92,
2026-12-10). `EtcdServer.applySnapshot.specSnapM` takes `hst : imageStOk (kvModel γr.kv A') (crevOf γr.kv A')` as a
pure premise (the certificate's, `dbImage`'s), beside the precondition's `mvccImage D (kvModel γr.kv A') (crevOf γr.kv
A') u`, `srvRLogLb γr.raft A'` and `isServerM` (the KV invariant inside `srvAtomicsM`). It follows from those three
(`snapImage_stOkM`), so a caller that holds the image but not the certificate's pure fact (a restart's window, the
crash line's `bkImg`/`srvDiskImageAt` route) can discharge it:

- **reachable**: mvcc's image of a history records its shape (the start's two empty revisions, then non-empty well-formed
  ones) and its compaction revision (`-1`, or a revision past `0`); with its puts short the state is reached by its
  commits, then one compaction (`mvccImage_reach.law`, proved in mvcc's internals, `mvcc/Api/ImageReach.lean`'s
  `mvccImage_reach`; taken as a law because that module is not on mvcc's importable list: a linking module passes it);
- **puts short**: the KV invariant's work log (`kvInvOn_keysA`);
- **short history**: the KV invariant's size facts `kvLogSmall` (`kvInvOn_shortA`): the model of a committed prefix at
  most `2 ^ 62` revisions.

Nothing here is reached by a `Link`/`Results`; no `sorry`, no axiom.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.ImageClass

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section kv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **mvcc's image of a history, its puts short, is a reachable state** (the law form of mvcc's
`mvcc.api.mvccImage_reach`, `mvcc/Api/ImageReach.lean`, which a linking module passes). -/
abbrev mvccImage_reach.law : Prop :=
  ∀ (D : backend.Data) (L : mvcc.Log) (c : Int) (u : Bool), mvcc.LogPutsLe etcdKeyMax L →
    mvcc.api.mvccImage (GF := GF) D L c u ⊢ ⌜mvcc.api.MvccReachable ⟨L, c, none⟩⌝

/-- **A committed prefix's model is short** (the KV invariant's size facts `kvLogSmall`, `kvInvOn_keysA`'s
pattern): the model of a prefix `A` of the committed log is the model of a prefix of the invariant's log, at most
`2 ^ 61` entries after a start log of at most `2 ^ 61` revisions. -/
theorem kvInvOn_shortA (γr : ReadNames) (A : List EntryModel) :
    ⊢ kvInv (GF := GF) γr.raft γr.kv -∗ srvRaftLogInv γr.raft -∗ srvRLogLb γr.raft A ={⊤}=∗
      ⌜(kvModel γr.kv A).length + 3 ≤ 2 ^ 63⌝ := by
  iintro #HkI #HrI #HA
  iunfold kvInv at HkI
  icases HkI with ⟨#HkI, -⟩
  have HkvM := kvMainN_sub
  iinv HkI with >Hi Hclose
  icases Hi with ⟨%Lf, HLf, Hσ', Hh, %Hok', #Hw, HG⟩
  imod srvRLog_lb γr.raft (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    Lf A $$ HrI HLf HA with ⟨HLf, %Hp⟩
  ihave %HAi := srvRLogLb_idx γr.raft A $$ HA
  imod Hclose $$ [HLf Hσ' Hh HG] with -
  · inext; iexists Lf; iframe HLf Hσ' Hh Hw HG; ipureintro; exact Hok'
  imodintro
  ipureintro
  obtain ⟨L', hL', hAL⟩ := kvRaftOfOn_of_lb γr.raft γr.kv.c0 γr.kv.ch0
    (srvAuthSt0, γr.kv.log0, []) A Lf Hok'.2.2.2.1 HAi Hp.1 (fun m hm => (Hp.2.1 m hm).1) Hp.2.2
  have e : kvModel γr.kv A = kvModel γr.kv L' := by unfold kvModel kvFold; rw [hAL]
  have hl := kvModel_length_le γr.kv L'
  have hs : kvLogSmall γr.kv Lf := Hok'.2.2.2.2.2.2.2.1
  have hle := hL'.length_le
  unfold kvLogSmall at hs
  rw [e]
  omega

/-- **A committed prefix's image: its state reachable and short** (`imageStOk`), from mvcc's image `mvccImage` of
the prefix's model at its compaction revision, the KV invariant and the raft log's (`kvInvOn_keysA`,
`kvInvOn_shortA`, `mvccImage_reach.law`). -/
theorem snapImage_stOk (Hr : mvccImage_reach.law (GF := GF)) (γr : ReadNames) (A' : List EntryModel)
    (D : backend.Data) (u : Bool) :
    ⊢ kvInv (GF := GF) γr.raft γr.kv -∗ srvRaftLogInv γr.raft -∗ srvRLogLb γr.raft A' -∗
      mvcc.api.mvccImage D (kvModel γr.kv A') (crevOf γr.kv A') u ={⊤}=∗
      ⌜imageStOk (kvModel γr.kv A') (crevOf γr.kv A')⌝ := by
  iintro #HkI #HrI #HA #Him
  imod kvInvOn_keysA γr A' $$ HkI HrI HA with %hk
  imod kvInvOn_shortA γr A' $$ HkI HrI HA with %hl
  ihave %hre := Hr D _ _ u hk $$ Him
  imodintro
  ipureintro
  exact ⟨hre, hl⟩

end kv

section server
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`applySnapshot`'s `hst` from its precondition** (`EtcdServer.applySnapshot.specSnapM`): the server's row
`isServerM` (its KV invariants), the image's committed log `srvRLogLb γr.raft A'` and mvcc's image `mvccImage D
(kvModel γr.kv A') (crevOf γr.kv A') u` give the image's state reachable and short. -/
theorem snapImage_stOkM (Hr : mvccImage_reach.law (GF := GF)) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (A' : List EntryModel)
    (D : backend.Data) (u : Bool) :
    isServerM s γ ci TM E ρ γr ∗ srvRLogLb γr.raft A' ∗
      mvcc.api.mvccImage D (kvModel γr.kv A') (crevOf γr.kv A') u ⊢
      |={⊤}=> ⌜imageStOk (kvModel γr.kv A') (crevOf γr.kv A')⌝ := by
  iintro ⟨#Hsrv, #HA, #Him⟩
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨-, -, -, -, Hat, -, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, Hki⟩
  ihave #Hinvs := srvKVInvsM_true s E γr $$ Hki
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨#HkI, -, #HrI, -⟩
  iapply (snapImage_stOk Hr γr A' D u) $$ HkI HrI HA Him

end server

end EtcdGrove
end Perennial
