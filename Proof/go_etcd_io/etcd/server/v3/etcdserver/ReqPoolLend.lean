/-
**What a request of a started member borrows from its pools** (`srvReqPools`), at either kind of member (#102 item 6,
2026-12-27): with levels 3 and 4 of its thread token, what it attaches with but for the level-5 token (`srvAttachRes`'s
reader slot of `wgMu` and right to read the store), and reader slots of the read loop's lock and of `bemu`. The peer and
the health routes both borrow this. No trusted text: definitions and proved lemmas.
* `etcdhttp.giveBackL_later`: `threadPool.giveBackL` for a copy under a later (the pool's invariant holds its
  copies under a later anyway). A fact of Perennial's `isThreadPoolL` (`notes/perennial-changes.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe
public import Perennial.Proof.ThreadPool

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section pool
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **Give a borrowed copy back from under a later** (`threadPool.giveBackL`, for `▷ R`: the pool's invariant
keeps its copies under the invariant's later). -/
theorem etcdhttp.giveBackL_later (N : Namespace) (l : Nat) (γ : GName) (R : IProp GF) (E : CoPset)
    (HN : ↑N ⊆ E) :
    threadPool.isThreadPoolL N l γ R ∗ threadPool.ownThreadLoan γ ∗ ▷ R ⊢ |={E}=> levelTok l := by
  iintro ⟨#Hinv, Hloan, HR⟩
  unfold threadPool.isThreadPoolL threadPool.ownThreadLoan
  iinv Hinv with Hi Hclose
  unfold threadPool.poolInvL
  icases Hi with ⟨%b, %m, >Hauth, >Htoks, HRs, >%Hle⟩
  icombine Hauth Hloan gives %Hb
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  imod ownTokAuth_delete_S γ b' $$ Hauth Hloan with Hauth
  icases (levelToks_add l b' 1).1 $$ Htoks with ⟨Htoks, Htok⟩
  imod Hclose $$ [Hauth Htoks HR HRs] with _
  · inext
    iexists b', m + 1
    simp only [List.replicate]
    iframe
    ipureintro; omega
  imodintro
  iexact Htok

end pool

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **What a request borrows with levels 3 and 4** (see the file header). -/
def srvReqLoan (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γg : GoNames) (nv : Bool) : IProp GF :=
  iprop((srvWgReaderAt s γg ∗ srvStoreRight γg E.γ E.γlv nv) ∗ srvBemuReaderAt s E.γbe E.γlv ∗ srvReadReader s γr)

/-- **The pools lend `srvReqLoan`**, any number of times, under a later. -/
theorem srvReqPools_borrow (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (nv : Bool) :
    srvReqPools (GF := GF) s E γr nv ⊢ ∃ γg : GoNames, □ (levelTok 3 ∗ levelTok 4 ={⊤}=∗
      ▷ srvReqLoan s E γr γg nv ∗ (▷ srvReqLoan s E γr γg nv ={⊤}=∗ levelTok 3 ∗ levelTok 4)) := by
  cases nv
  · simp only [srvReqPools, Bool.false_eq_true, ↓reduceIte]
    iintro #Hp
    iunfold srvStopPools at Hp
    icases Hp with ⟨%γ, %γv, %γg, #Hp, #Hv⟩
    iexists γg
    iintro !> ⟨H3, H4⟩
    imod threadPool.borrowL srvRunN 3 γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hp $H3] with ⟨HI, Hl⟩
    imod threadPool.borrowL srvVerN 4 γv _ ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hv $H4] with ⟨HJ, Hlv⟩
    icases HI with ⟨⟨Htk, Hrv⟩, Hrd, Hbe⟩
    icases HJ with ⟨Hbn, Hwg⟩
    imodintro
    isplitl [Htk Hrd Hbn Hwg]
    · inext
      simp only [srvReqLoan, srvStoreRight, Bool.false_eq_true, ↓reduceIte]
      iframe Htk Hrd Hbn Hwg
    simp only [srvReqLoan, srvStoreRight, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨⟨Hwg, Htk⟩, Hbn, Hrd⟩
    imod etcdhttp.giveBackL_later srvRunN 3 γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hp $Hl Htk Hrv Hrd Hbe] with H3
    · inext; iframe Htk Hrv Hrd Hbe
    imod etcdhttp.giveBackL_later srvVerN 4 γv _ ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hv $Hlv Hbn Hwg] with H4
    · inext; iframe Hbn Hwg
    imodintro
    iframe H3 H4
  · simp only [srvReqPools, ↓reduceIte]
    iintro ⟨#Hp, #Hv⟩
    iunfold srvRunPool at Hp
    icases Hp with ⟨%γ, #Hp⟩
    iunfold srvVerPool at Hv
    icases Hv with ⟨%γv, %γg, #Hn, #Hv⟩
    iexists γg
    iintro !> ⟨H3, H4⟩
    imod threadPool.borrowL srvRunN 3 γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hp $H3] with ⟨HI, Hl⟩
    imod threadPool.borrowL srvVerN 4 γv _ ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hv $H4] with ⟨HJ, Hlv⟩
    iunfold srvReqReader at HI
    icases HI with ⟨⟨Hm, Hrv⟩, Hrd, Hbe⟩
    icases HJ with ⟨⟨Hbn, Hfl⟩, Hwg⟩
    imodintro
    isplitl [Hm Hfl Hrd Hbn Hwg]
    · inext
      simp only [srvReqLoan, srvStoreRight, srvReqRd, ↓reduceIte]
      iframe Hm Hfl Hrd Hbn Hwg Hn
    simp only [srvReqLoan, srvStoreRight, srvReqRd, ↓reduceIte]
    iintro ⟨⟨Hwg, -, Hm, Hfl⟩, Hbn, Hrd⟩
    imod etcdhttp.giveBackL_later srvRunN 3 γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hp $Hl Hm Hrv Hrd Hbe] with H3
    · inext; iunfold srvReqReader; iframe Hm Hrv Hrd Hbe
    imod etcdhttp.giveBackL_later srvVerN 4 γv _ ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hv $Hlv Hbn Hfl Hwg] with H4
    · inext; iframe Hbn Hfl Hwg
    imodintro
    iframe H3 H4

end lend

end EtcdGrove
end Perennial
