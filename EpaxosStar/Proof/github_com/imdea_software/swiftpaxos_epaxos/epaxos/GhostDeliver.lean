/-
The receipt of a peer message over `CSys` and the bag network (the part `EpaxosStar/`'s own; as
`Epaxos/`'s `GhostDeliver.lean`, over the stream relation `netOk`; plan §12.11, §12.14).

The stream `fr → to` is `mid ++ outbox` (`netOk`), each entry of `mid` tagged with its wire position (or
`none`: dropped by `SendMsg`). Taking out any entry (`netOk_pick`) leaves the relation with the entry's
tag removed and its position, if any, delivered: what both the run loop's delivery (`CStep.deliver`) and
a loss (`CStep.lose`) do to the stream.

* `ep_deliverB`: replica `to` idle takes wire message `w` at position `k` of the stream from `fr` (its
  `msgSent` fact and delivery token), `absMsg w = some m`: the position's tag names an entry `m` of
  `core.net fr to`, delivered (`CStep.deliver`, every peer alive: the lead's decision (c′)), the token kept
  by the invariant. With what the step knows of the pre-state (`deliverPre`).
* `ep_deliver_absB`: a wire message with a delivery token is a protocol message (`absMsg w ≠ none`): every
  position of the protocol list was written by `ep_sendUpd`, with `absMsg w = some m`, so the beacons take
  no position and their receipt is no step.
* `ep_loseB`: a written message whose delivery token the receiver gives up is lost (`CStep.lose`);
  `ep_sendDropB`: `SendMsg` drops the head of the outbox and the code-level system loses it at once
  (`CStep.hand` then `CStep.lose`; no `none` tag left, unlike `ep_sendLostB`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.GhostStep

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## Taking a message out of a stream -/

/-- `S` with a message of the stream `fr → to` taken out, `rest` the others (`CStep.lose`'s result; a
delivery's first half). -/
def picked (S : CSys) (fr to : Nat) (rest : List (model.Msg WCmd)) : CSys :=
  { S with core := { S.core with net := upd S.core.net fr (upd (S.core.net fr) to rest) } }

theorem picked_net_same (S : CSys) (fr to : Nat) (rest : List (model.Msg WCmd)) :
    (picked S fr to rest).core.net fr to = rest := by
  simp [picked]

theorem picked_net_other (S : CSys) (fr to : Nat) (rest : List (model.Msg WCmd)) {f t : Nat}
    (h : (f, t) ≠ (fr, to)) : (picked S fr to rest).core.net f t = S.core.net f t := by
  simp only [picked]
  by_cases hf : f = fr
  · subst hf
    have ht : t ≠ to := fun e => h (by rw [e])
    simp [ht]
  · simp [hf]

theorem netOk_picked_other {S : CSys} {fr to : Nat} {rest : List (model.Msg WCmd)} {f t : Nat}
    (h : (f, t) ≠ (fr, to)) (ws : List wmsg.Msg) (tags : List (Option Nat)) (dl : List Nat) :
    netOk (picked S fr to rest) f t ws tags dl ↔ netOk S f t ws tags dl := by
  unfold netOk
  rw [picked_net_other S fr to rest h]
  exact Iff.rfl

/-- The tags left and the positions delivered, after the entry `j` (tag `t`) is taken out: the same
positions. -/
theorem tags_pick_perm {tags : List (Option Nat)} {j : Nat} {t : Option Nat}
    (hj : tags[j]? = some t) (dl : List Nat) :
    ((tags.eraseIdx j).filterMap id ++ (dl ++ t.toList)).Perm (tags.filterMap id ++ dl) := by
  have hjl : j < tags.length := (List.getElem?_eq_some_iff.mp hj).1
  have htj : tags[j] = t := (List.getElem?_eq_some_iff.mp hj).2
  have htags : tags = tags.take j ++ t :: tags.drop (j + 1) := by
    rw [← htj, ← List.drop_eq_getElem_cons hjl, List.take_append_drop]
  rw [List.eraseIdx_eq_take_drop_succ]
  have e : tags.filterMap id = (tags.take j ++ t :: tags.drop (j + 1)).filterMap id :=
    congrArg _ htags
  rw [e]
  cases t with
  | none => simp
  | some k =>
    simp only [List.filterMap_append, List.filterMap_cons, id_eq, Option.toList_some]
    generalize List.filterMap id (List.take j tags) = A
    generalize List.filterMap id (List.drop (j + 1) tags) = B
    have h1 : A ++ B ++ (dl ++ [k]) = (A ++ (B ++ dl)) ++ [k] := by simp
    have h2 : A ++ k :: B ++ dl = A ++ k :: (B ++ dl) := by simp
    rw [h1, h2]
    exact (List.perm_append_singleton k _).trans List.perm_middle.symm

/-- **Any entry of the stream's handed part taken out** (a delivery or a loss): the entry `j` of `mid`
(tag `t`) is a message `m` of `core.net fr to` handed to `SendMsg` (`Picked`, `handed`), the wire message
its tag names is `m`'s, and the relation holds of the stream without it, the tag removed and its position
delivered. -/
theorem netOk_pick {S : CSys} {fr to : Nat} {ws : List wmsg.Msg} {tags : List (Option Nat)}
    {dl : List Nat} {j : Nat} {t : Option Nat} (h : netOk S fr to ws tags dl)
    (hj : tags[j]? = some t) :
    ∃ (m : model.Msg WCmd) (rest : List (model.Msg WCmd)),
      Picked (S.core.net fr to) m rest ∧ S.handed fr to rest ∧
      (∀ k, t = some k → ∃ w, ws[k]? = some w ∧ absMsg w = some m) ∧
      netOk (picked S fr to rest) fr to ws (tags.eraseIdx j) (dl ++ t.toList) := by
  obtain ⟨mid, hnet, hlen, htag, hnd, hiff⟩ := h
  have hjl : j < tags.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjm : j < mid.length := hlen ▸ hjl
  have hperm := tags_pick_perm hj dl
  refine ⟨mid[j], mid.eraseIdx j ++ S.outbox fr to,
    ⟨mid.take j, mid.drop (j + 1) ++ S.outbox fr to, ?_, ?_⟩, ⟨mid.eraseIdx j, rfl⟩, ?_, ?_⟩
  · rw [hnet, ← List.cons_append, ← List.append_assoc, ← List.drop_eq_getElem_cons hjm,
      List.take_append_drop]
  · rw [List.eraseIdx_eq_take_drop_succ]; simp
  · rintro k rfl
    obtain ⟨w, m', hw, hm, hab⟩ := htag j k hj
    rw [List.getElem?_eq_getElem hjm] at hm
    cases hm
    exact ⟨w, hw, hab⟩
  · refine ⟨mid.eraseIdx j, by rw [picked_net_same]; rfl, ?_, ?_, ?_, ?_⟩
    · simp [List.length_eraseIdx, hjm, hlen]
    · intro j' k hj'
      rw [List.getElem?_eraseIdx] at hj'
      rw [List.getElem?_eraseIdx]
      by_cases hlt : j' < j
      · simp only [hlt, ↓reduceIte] at hj' ⊢
        obtain ⟨w, m', hw, hm, hab⟩ := htag j' k hj'
        exact ⟨w, m', hw, hm, hab⟩
      · simp only [hlt, ↓reduceIte] at hj' ⊢
        obtain ⟨w, m', hw, hm, hab⟩ := htag (j' + 1) k hj'
        exact ⟨w, m', hw, hm, hab⟩
    · exact hperm.nodup_iff.2 hnd
    · intro k
      rw [hiff k]
      have := hperm.mem_iff (a := k)
      simp only [List.mem_append] at this ⊢
      exact this.symm

/-- `CSys.deliver` is the loss of the message followed by the handler's step. -/
theorem deliver_eq (S : CSys) (fr to : Nat) (alive : Nat → Bool) (m : model.Msg WCmd)
    (rest : List (model.Msg WCmd)) (σ : RS) (hσ : S.core.rs to = σ) :
    S.deliver fr to alive m rest =
      (picked S fr to rest).handle ((picked S fr to rest).core.apply to (hMsg σ alive m).1
        (hMsg σ alive m).2) to (hMsg σ alive m).2 := by
  subst hσ; rfl

/-- What a delivery's ghost step knows of the system before the step (M2's theorem gives `CInv S`). -/
def deliverPre (fr to : Nat) (m : model.Msg WCmd) (σ : RS) : Prop :=
  ∃ (S : CSys) (rest : List (model.Msg WCmd)), CReachable S ∧ to < nR ∧ S.core.rs to = σ ∧ S.idle to ∧
    Picked (S.core.net fr to) m rest ∧ S.handed fr to rest

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [EpCfg]

/-- The stream `f → t`'s cell, taken out of the streams' part, to be put back at any `S'` whose other
cells are `S`'s (`netInvB_acc` with the system chosen after the cell is read). -/
theorem netInvB_acc_all (γ : EpNames) (S : CSys) (f t : Nat) (hf : f < nR) (ht : t < nR)
    (hne : f ≠ t) :
    netInvB (GF := GF) γ S ⊢ netEntryB γ S f t ∗ ∀ S' : CSys,
      ⌜∀ f' t', (f', t') ≠ (f, t) → netEntryB (GF := GF) γ S' f' t' = netEntryB γ S f' t'⌝ -∗
      netEntryB γ S' f t -∗ netInvB γ S' := by
  iintro H
  iunfold netInvB at H
  ihave ⟨Hrow, Hrows⟩ := BigSepL.bigSepL_lookup_acc_impl (range_getElem? hf) $$ H
  ihave ⟨Hc, Hrow⟩ := BigSepL.bigSepL_lookup_acc_impl (range_getElem? ht) $$ Hrow
  irevert Hc
  simp only [netCellB, hne, ite_false]
  iintro Hc
  iframe Hc
  iintro %S' %h Hc
  ispecialize Hrow $$ %(fun _ to => netCellB (GF := GF) γ S' f to)
  ihave Hrow := Hrow $$ [] [Hc]
  · imodintro
    iintro %k %t' %hk %hkt H
    obtain ⟨rfl, -⟩ := range_getElem?_eq hk
    simp only []
    unfold netCellB
    rw [h f t' (by simp [hkt])]
    iexact H
  · simp only [netCellB, hne, ite_false]; iexact Hc
  iunfold netInvB
  iapply Hrows $$ %(fun _ fr => iprop([∗list] to ∈ List.range nR, netCellB (GF := GF) γ S' fr to)) [] Hrow
  imodintro
  iintro %k %f' %hk %hkf H
  obtain ⟨rfl, -⟩ := range_getElem?_eq hk
  simp only []
  iapply BigSepL.bigSepL_mono ?_ $$ H
  intro _ t' _
  unfold netCellB
  rw [h f' t' (by simp [hkf])]

theorem netEntryB_picked_other (γ : EpNames) (S : CSys) (fr to : Nat) (rest : List (model.Msg WCmd))
    (f' t' : Nat) (h : (f', t') ≠ (fr, to)) :
    netEntryB (GF := GF) γ (picked S fr to rest) f' t' = netEntryB γ S f' t' := by
  unfold netEntryB
  congr 1; funext ws; congr 1; funext tags; congr 1; funext dl
  rw [show netOk (picked S fr to rest) f' t' ws tags dl = netOk S f' t' ws tags dl from
    propext (netOk_picked_other h ws tags dl)]

theorem sysAuthB_picked (γ : EpNames) (S : CSys) (fr to : Nat) (rest : List (model.Msg WCmd)) :
    sysAuthB (GF := GF) γ (picked S fr to rest) = sysAuthB γ S := rfl

/-- A position's delivery token is not among the delivered positions' (kept by the invariant). -/
theorem deliv_not_mem (γ : EpNames) (fr to k : Nat) (dl : List Nat) :
    ([∗list] d ∈ dl, delivTok (GF := GF) γ to fr d) -∗ delivTok γ to fr k -∗
      ([∗list] d ∈ dl, delivTok γ to fr d) ∗ delivTok γ to fr k ∗ ⌜k ∉ dl⌝ := by
  iintro Hd Ht
  ihave %hk : ⌜k ∉ dl⌝ $$ [Hd Ht]
  · iintro %hmem
    ihave ⟨Hk, -⟩ := BigSepL.bigSepL_mem_acc hmem $$ Hd
    iapply delivTok_excl $$ Hk Ht
  iframe
  ipureintro; exact hk

/-- The cell's facts about a written position `k` whose delivery token is held: its tag's entry. -/
theorem tag_of_tok {S : CSys} {fr to : Nat} {ws : List wmsg.Msg} {tags : List (Option Nat)}
    {dl : List Nat} {k : Nat} {w : wmsg.Msg} (hok : netOk S fr to ws tags dl) (hw : ws[k]? = some w)
    (hk : k ∉ dl) : ∃ j : Nat, tags[j]? = some (some k) := by
  obtain ⟨_, _, _, _, _, hiff⟩ := hok
  have hlt : k < ws.length := (List.getElem?_eq_some_iff.mp hw).1
  rcases (hiff k).1 hlt with h | h
  · obtain ⟨a, ha, hak⟩ := List.mem_filterMap.1 h
    obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha
    exact ⟨j, by rw [List.getElem?_eq_getElem hj, hja]; simpa using hak⟩
  · exact absurd h hk

/-- **The run loop's receipt of a peer message** (`CStep.deliver`): replica `to`, idle, takes the wire
message `w` at position `k` of the stream from `fr` (its `msgSent` fact and delivery token), the model's
`m`; every peer alive (the lead's decision (c′)). -/
theorem ep_deliverB (γ : EpNames) (N : Namespace) (E : CoPset) (to : Nat) (σ : RS) (fr k : Nat)
    (w : wmsg.Msg) (m : model.Msg WCmd) (hE : ↑N ⊆ E) (hto : to < nR) (hfr : fr < nR) (hne : fr ≠ to)
    (hw : absMsg w = some m) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ repFragB γ to σ -∗ repIdleB γ to -∗ msgSent γ fr to k w -∗
      delivTok γ to fr k -∗ £ 1 ={E}=∗
      ⌜deliverPre fr to m σ⌝ ∗ repFragB γ to (hMsg σ (fun _ => true) m).1 ∗
        outsOkB γ to (hMsg σ (fun _ => true) m).2 := by
  iintro #Hinv Hf Hidle #Hsent Htok Hlc
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := E \ ↑N) $$ Hlc Hi with Hi
  iunfold epInvB at Hi
  icases Hi with ⟨%S, Ha, %hR, Hkv, Hfired, Hn, Hops⟩
  ihave ⟨He, Hn⟩ := netInvB_acc_all γ S fr to hfr hto hne $$ Hn
  iunfold netEntryB at He
  icases He with ⟨%ws, %tags, %dl, Hc, %hok, Hd⟩
  ihave %hwk := sentHalf_lookup $$ Hc Hsent
  ihave ⟨Hd, Htok, %hkd⟩ := deliv_not_mem γ fr to k dl $$ Hd Htok
  obtain ⟨j, hj⟩ := tag_of_tok hok hwk hkd
  obtain ⟨m', rest, hpick, hhand, hmw, hok'⟩ := netOk_pick hok hj
  obtain ⟨w', hw', hm'⟩ := hmw k rfl
  have hmm : m' = m := by
    rw [hwk] at hw'; cases hw'; rw [hw] at hm'; exact (Option.some.inj hm').symm
  subst hmm
  let Sp := picked S fr to rest
  let outs := (hMsg σ (fun _ => true) m').2
  irevert Ha
  rw [← sysAuthB_picked γ S fr to rest]
  iintro Ha
  imod ghost_handleB γ Sp to σ (hMsg σ (fun _ => true) m').1 outs hto
    (Mono.hMsg (Mono.refl σ) (fun _ => true) m').crt $$ Ha Hf Hidle with ⟨%hpre, Ha, Hf, Ho⟩
  have hσ : S.core.rs to = σ := hpre.1
  have hidle : S.idle to := hpre.2.1
  let S' := S.deliver fr to (fun _ => true) m' rest
  have eS' : S' = Sp.handle (Sp.core.apply to (hMsg σ (fun _ => true) m').1 outs) to outs :=
    deliver_eq S fr to _ m' rest σ hσ
  have hR' : CReachable S' :=
    creachable_step hR (CStep.deliver S fr to (fun _ => true) m' rest hto hidle hpick hhand)
  have hnS' : ∀ f t ws tags dl, netOk S' f t ws tags dl ↔ netOk Sp f t ws tags dl := by
    intro f t ws tags dl; rw [eS']; exact netOk_handle_apply Sp to _ outs f t ws tags dl
  ihave Hn := Hn $$ %S' %(fun f' t' h => by
      unfold netEntryB
      congr 1; funext ws; congr 1; funext tags; congr 1; funext dl
      rw [propext (hnS' f' t' ws tags dl), propext (netOk_picked_other h ws tags dl)]) [Hc Hd Htok]
  · iunfold netEntryB
    iexists ws, tags.eraseIdx j, dl ++ [k]
    iframe Hc
    isplitr
    · ipureintro; exact (hnS' _ _ _ _ _).2 hok'
    iapply BigSepL.bigSepL_snoc.2
    iframe
  imod Hclose $$ [Ha Hkv Hfired Hn Hops] with -
  · inext
    iunfold epInvB
    iexists S'
    rw [eS']
    iframe Ha
    isplitr; · ipureintro; rw [← eS']; exact hR'
    rw [← eS']
    rw [show S'.kv = S.kv from rfl, show S'.fired = S.fired from rfl, show S'.ops = S.ops from rfl]
    iframe
  imodintro
  isplitr
  · ipureintro; exact ⟨S, rest, hR, hto, hσ, hidle, hpick, hhand⟩
  iframe

/-- **A wire message with a delivery token is a protocol message**: every position of the protocol
list was written with `absMsg w = some m` (`ep_sendUpd`), so a beacon (`absMsg w = none`) never carries
one, and its receipt is no step. -/
theorem ep_deliver_absB (γ : EpNames) (N : Namespace) (E : CoPset) (to fr k : Nat) (w : wmsg.Msg)
    (hE : ↑N ⊆ E) (hto : to < nR) (hfr : fr < nR) (hne : fr ≠ to) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ msgSent γ fr to k w -∗ delivTok γ to fr k ={E}=∗
      delivTok γ to fr k ∗ ⌜∃ m, absMsg w = some m⌝ := by
  iintro #Hinv #Hsent Htok
  iinv Hinv with Hi Hclose
  iunfold epInvB at Hi
  icases Hi with ⟨%S, >Ha, >%hR, Hkv, Hfired, >Hn, Hops⟩
  ihave ⟨He, Hn⟩ := netInvB_acc_all γ S fr to hfr hto hne $$ Hn
  iunfold netEntryB at He
  icases He with ⟨%ws, %tags, %dl, Hc, %hok, Hd⟩
  ihave %hwk := sentHalf_lookup $$ Hc Hsent
  ihave ⟨Hd, Htok, %hkd⟩ := deliv_not_mem γ fr to k dl $$ Hd Htok
  obtain ⟨j, hj⟩ := tag_of_tok hok hwk hkd
  have habs : ∃ m, absMsg w = some m := by
    obtain ⟨_, _, _, htag, _⟩ := hok
    obtain ⟨w', m, hw', -, hm⟩ := htag j k hj
    rw [hwk] at hw'; cases hw'; exact ⟨m, hm⟩
  ihave Hn := Hn $$ %S %(fun _ _ _ => rfl) [Hc Hd]
  · iunfold netEntryB
    iexists ws, tags, dl
    iframe
    ipureintro; exact hok
  imod Hclose $$ [Ha Hkv Hfired Hn Hops] with -
  · inext
    iunfold epInvB
    iexists S
    iframe
    ipureintro; exact hR
  imodintro
  iframe
  ipureintro; exact habs

/-- **A written message given up** (`CStep.lose`): the receiver's delivery token for position `k` of the
stream from `fr` is consumed, the entry its tag names lost. -/
theorem ep_loseB (γ : EpNames) (N : Namespace) (E : CoPset) (to fr k : Nat) (w : wmsg.Msg)
    (hE : ↑N ⊆ E) (hto : to < nR) (hfr : fr < nR) (hne : fr ≠ to) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ msgSent γ fr to k w -∗ delivTok γ to fr k ={E}=∗ True := by
  iintro #Hinv #Hsent Htok
  iinv Hinv with Hi Hclose
  iunfold epInvB at Hi
  icases Hi with ⟨%S, >Ha, >%hR, Hkv, Hfired, >Hn, Hops⟩
  ihave ⟨He, Hn⟩ := netInvB_acc_all γ S fr to hfr hto hne $$ Hn
  iunfold netEntryB at He
  icases He with ⟨%ws, %tags, %dl, Hc, %hok, Hd⟩
  ihave %hwk := sentHalf_lookup $$ Hc Hsent
  ihave ⟨Hd, Htok, %hkd⟩ := deliv_not_mem γ fr to k dl $$ Hd Htok
  obtain ⟨j, hj⟩ := tag_of_tok hok hwk hkd
  obtain ⟨m, rest, hpick, hhand, -, hok'⟩ := netOk_pick hok hj
  let S' := picked S fr to rest
  have hR' : CReachable S' := creachable_step hR (CStep.lose S fr to m rest hpick hhand)
  ihave Hn := Hn $$ %S' %(fun f' t' h => netEntryB_picked_other γ S fr to rest f' t' h) [Hc Hd Htok]
  · iunfold netEntryB
    iexists ws, tags.eraseIdx j, dl ++ [k]
    iframe Hc
    isplitr
    · ipureintro; exact hok'
    iapply BigSepL.bigSepL_snoc.2
    iframe
  imod Hclose $$ [Ha Hkv Hfired Hn Hops] with -
  · inext
    iunfold epInvB
    iexists S'
    rw [show sysAuthB (GF := GF) γ S' = sysAuthB γ S from rfl]
    iframe Ha
    isplitr; · ipureintro; exact hR'
    rw [show S'.kv = S.kv from rfl, show S'.fired = S.fired from rfl, show S'.ops = S.ops from rfl]
    iframe
  imodintro
  itrivial

/-- **`SendMsg` drops the head `m` of replica `i`'s outbox to `to`** (writer `nil`, or a peer the code
skipped: (c′)), and the code-level system loses it at once: `CStep.hand`, then `CStep.lose` of the same
message (the relation keeps no `none` tag for it, unlike `ep_sendLostB`). -/
theorem ep_sendDropB (γ : EpNames) (N : Namespace) (E : CoPset) (i to : Nat) (m : model.Msg WCmd)
    (rest : List (model.Msg WCmd)) (hE : ↑N ⊆ E) (hne : i ≠ to) :
    ⊢ inv N (epInvB (GF := GF) γ) -∗ outboxFragB γ i to (m :: rest) ={E}=∗ outboxFragB γ i to rest := by
  iintro #Hinv Hob
  iinv Hinv with Hi Hclose
  iunfold epInvB at Hi
  icases Hi with ⟨%S, >Ha, >%hR, Hkv, Hfired, >Hn, Hops⟩
  ihave %hob := outbox_agreeB γ S i to _ $$ Ha Hob
  ihave %hit : ⌜i < nR ∧ to < nR⌝ $$ [Hob]
  · iunfold outboxFragB at Hob; icases Hob with ⟨%h, -⟩; ipureintro; exact h
  let S1 := handed' S i to rest
  have hR1 : CReachable S1 := creachable_step hR (handed'_step S i to m rest hob)
  ihave ⟨He, Hn⟩ := netInvB_acc_all γ S i to hit.1 hit.2 hne $$ Hn
  iunfold netEntryB at He
  icases He with ⟨%ws, %tags, %dl, Hc, %hok, Hd⟩
  have hok1 := netOk_drop hok hob
  have hj : (tags ++ [none])[tags.length]? = some none := by simp
  obtain ⟨m', rest', hpick, hhand, -, hok'⟩ := netOk_pick hok1 hj
  let S' := picked S1 i to rest'
  have hR' : CReachable S' := creachable_step hR1 (CStep.lose S1 i to m' rest' hpick hhand)
  imod outbox_updateB γ S S1 i to (m :: rest) (fun j t h => handed'_outbox_other S i to rest j t h)
    ⟨rfl, rfl, rfl, fun _ => List.Subperm.refl _⟩ ⟨rfl, rfl⟩ $$ Ha Hob with ⟨Ha, Hob⟩
  ihave Hn := Hn $$ %S' %(fun f' t' h => by
      rw [netEntryB_picked_other γ S1 i to rest' f' t' h]
      exact netEntryB_other γ S i to rest f' t' h) [Hc Hd]
  · iunfold netEntryB
    iexists ws, (tags ++ [none]).eraseIdx tags.length, dl ++ []
    iframe Hc
    isplitr
    · ipureintro; exact hok'
    rw [List.append_nil]
    iframe
  imod Hclose $$ [Ha Hkv Hfired Hn Hops] with -
  · inext
    iunfold epInvB
    iexists S'
    rw [show sysAuthB (GF := GF) γ S' = sysAuthB γ S1 from rfl]
    iframe Ha
    isplitr; · ipureintro; exact hR'
    rw [show S'.kv = S.kv from rfl, show S'.fired = S.fired from rfl, show S'.ops = S.ops from rfl]
    iframe
  imodintro
  simp [S1, handed']
  iexact Hob

end ghost

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
