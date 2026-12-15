import SenecaAccess.Message

/-!
# What an answer reads

The rule reads a query only at the keys that the policy names
(`Policy.allows_congr_keys`).

The entity check reads one thing more. It leaves a pair out of an exclusion
where the pair's key was left out (`leftOut`): the query has no value for
it, and the key is a derived value, a system value, or a field of a named
record that was not passed. So two queries get the same answer from the
entity check where they agree on every key that the policy names, and leave
each key of an exclusion out alike (`Policy.allows_asked_congr_exclusions`).
Two queries that agree on a key leave it out alike where they agree on
whether its record was passed (`leftOut_congr_passed`).

The query that the entity check asks is gathered from the message, the
actor's facts and the entity (`gather`), and each key is read from one of
them or two (`gather_congr`). So the entity check reads an entity at the
fields of stored records and the derived values that the policy names, and
at whether each record that an exclusion names was passed
(`Policy.allowsEntity_congr_entity`). It reads nothing else of the entity:
an entity that is cut down to those keys (`onlyKeys`, `Policy.reads`) gets
the same answer (`Policy.allowsEntity_onlyKeys`), and a list of entities
that are cut down so is the list, cut down (`Policy.visible_onlyKeys`).

Those are keys of the entity as the check is passed it. A derived value is
among them, and it is no field of a store: the calling code works it out,
and nothing here says from which fields.

The check that is passed names (`Policy.check`) tests every name before it
gathers the facts. Where the names meet its conditions, it gives the answer
of the entity that is cut down (`Policy.check_eq_onlyKeys`). Where a name
breaks one, it is an error, whatever the policy reads.

The calling code may pass shorter lists. Take a list of keys that holds
each key which the policy reads. Keep the fields of the entity and the
derived values whose keys the list holds (`cutFields`, `cutDerived`), and
each record of which the list holds the mark or the key of a field, whole
(`cutRecords`). Where the names of the whole lists meet the conditions, the
check gives one answer of the whole lists and of the shorter ones
(`Policy.check_cut`).

Of the message, the entity check reads the keys that the policy names
(`Policy.allowsEntity_congr_message_keys`). Of the actor's facts, it reads
each field of a stored record and each system value that the policy names,
and whether the facts state the mark of each record that an exclusion names
(`Policy.allowsEntity_congr_actor`).
-/

namespace SenecaAccess

open Patrun

/-- Two queries that agree on a key leave it out alike where they agree on
whether its record was passed. The record of the actor is always passed, so
nothing is asked of it. -/
theorem leftOut_congr_passed {query other : Query} {key : Key} (hkey : query key = other key)
    (hrecord : ∀ record, recordOf key = some record → record ≠ "actor" →
      (query (markRecord record)).isNone = (other (markRecord record)).isNone) :
    leftOut query key = leftOut other key := by
  unfold leftOut
  rw [hkey]
  cases hsource : sourceOf key with
  | message => rfl
  | stored =>
    cases hfound : recordOf key with
    | none => rfl
    | some record =>
      simp only
      by_cases hactor : record = "actor"
      · simp [hactor]
      · rw [hrecord record hfound hactor]
  | derived => rfl
  | system => rfl

/-- Two queries that agree on a key, and on the mark of its record, leave
the key out alike. -/
theorem leftOut_congr {query other : Query} {key : Key} (hkey : query key = other key)
    (hrecord : ∀ record, recordOf key = some record →
      query (markRecord record) = other (markRecord record)) :
    leftOut query key = leftOut other key :=
  leftOut_congr_passed hkey fun record hfound _ => by rw [hrecord record hfound]

/--
**What gathering reads at a key.** A key of the message is read from the
message. A field of a stored record is read from the actor's facts and from
the entity. A derived value is read from the entity, and a system value from
the actor's facts.
-/
theorem gather_congr {message actor entity otherMessage otherActor otherEntity : Query}
    {key : Key}
    (hmessage : sourceOf key = .message → message key = otherMessage key)
    (hactor : sourceOf key = .stored ∨ sourceOf key = .system → actor key = otherActor key)
    (hentity : sourceOf key = .stored ∨ sourceOf key = .derived →
      entity key = otherEntity key) :
    gather message actor entity key = gather otherMessage otherActor otherEntity key := by
  unfold gather
  cases hsource : sourceOf key with
  | message => exact hmessage hsource
  | stored =>
    simp only
    rw [hactor (.inl hsource), hentity (.inl hsource)]
  | derived => exact hentity (.inr hsource)
  | system => exact hactor (.inr hsource)

/-- A query cut down to the keys of a list. It keeps its value for each of
those keys, and has none for any other. -/
def onlyKeys (keys : List Key) (query : Query) : Query :=
  fun key => if key ∈ keys then query key else none

/-- A query that is cut down keeps its value for a key of the list. -/
theorem onlyKeys_of_mem {keys : List Key} {query : Query} {key : Key} (hmem : key ∈ keys) :
    onlyKeys keys query key = query key := by
  simp [onlyKeys, hmem]

/-! ## Shorter lists -/

section Cut

variable {keys : List Key} {key : Key}
variable {actorFields fields derived : List (String × Value)}
variable {records : List (String × List (String × Value))}

/-- The fields of an entity whose keys a list holds. -/
def cutFields (keys : List Key) (fields : List (String × Value)) : List (String × Value) :=
  fields.filter fun field => decide (markField field.1 ∈ keys)

/-- The derived values whose keys a list holds. -/
def cutDerived (keys : List Key) (derived : List (String × Value)) : List (String × Value) :=
  derived.filter fun value => decide (markDerived value.1 ∈ keys)

/-- The records of which a list of keys holds the mark, or the key of a
field. Each is kept whole. -/
def cutRecords (keys : List Key) (records : List (String × List (String × Value))) :
    List (String × List (String × Value)) :=
  records.filter fun record =>
    decide (markRecord record.1 ∈ keys ∨
      ∃ field ∈ record.2, markRecordField record.1 field.1 ∈ keys)

/-- A list of pairs that keeps every pair under a key gives the key the
value that the whole list gives it. -/
theorem queryOf_filter {pairs : List (Key × Value)} {keep : Key × Value → Bool}
    (hkeep : ∀ pair ∈ pairs, pair.1 = key → keep pair = true) :
    queryOf (pairs.filter keep) key = queryOf pairs key := by
  induction pairs with
  | nil => rfl
  | cons head tail ih =>
    have htail := ih fun pair hmem => hkeep pair (List.mem_cons_of_mem _ hmem)
    by_cases hhead : keep head = true
    · rw [List.filter_cons_of_pos hhead]
      show queryOf ([head] ++ tail.filter keep) key = queryOf ([head] ++ tail) key
      rw [queryOf_append, queryOf_append, htail]
    · rw [List.filter_cons_of_neg hhead]
      have hne : ∀ pair ∈ [head], pair.1 ≠ key := by
        intro pair hmem hsame
        rw [List.mem_singleton.mp hmem] at hsame
        exact hhead (hkeep head (List.mem_cons_self ..) hsame)
      show queryOf (tail.filter keep) key = queryOf ([head] ++ tail) key
      rw [queryOf_append, queryOf_eq_none_of_ne hne, htail]
      rfl

/-- Blocks of pairs, filtered so that each block which is left out has no
pair under a key, give the key the value that all the blocks give it. -/
theorem queryOf_flatMap_filter {α : Type} {blocks : List α} {facts : α → List (Key × Value)}
    {keep : α → Bool}
    (hdrop : ∀ block ∈ blocks, ¬ keep block = true → ∀ pair ∈ facts block, pair.1 ≠ key) :
    queryOf ((blocks.filter keep).flatMap facts) key = queryOf (blocks.flatMap facts) key := by
  induction blocks with
  | nil => rfl
  | cons head tail ih =>
    have htail := ih fun block hmem => hdrop block (List.mem_cons_of_mem _ hmem)
    by_cases hhead : keep head = true
    · rw [List.filter_cons_of_pos hhead, List.flatMap_cons, List.flatMap_cons, queryOf_append,
        queryOf_append, htail]
    · rw [List.filter_cons_of_neg hhead, List.flatMap_cons, queryOf_append,
        queryOf_eq_none_of_ne (hdrop head (List.mem_cons_self ..) hhead), htail]
      rfl

/-- The fields that are kept give a key of the list the value that all the
fields give it. -/
theorem queryOf_entityFacts_cut (hkey : key ∈ keys) :
    queryOf (entityFacts (cutFields keys fields)) key = queryOf (entityFacts fields) key := by
  have hfilter : entityFacts (cutFields keys fields) =
      (entityFacts fields).filter fun pair => decide (pair.1 ∈ keys) := by
    unfold entityFacts cutFields
    rw [List.filter_map]
    rfl
  rw [hfilter]
  exact queryOf_filter fun pair _ hsame => decide_eq_true (hsame ▸ hkey)

/-- The derived values that are kept give a key of the list the value that
all the derived values give it. -/
theorem queryOf_derivedFacts_cut (hkey : key ∈ keys) :
    queryOf (derivedFacts (cutDerived keys derived)) key = queryOf (derivedFacts derived) key := by
  have hfilter : derivedFacts (cutDerived keys derived) =
      (derivedFacts derived).filter fun pair => decide (pair.1 ∈ keys) := by
    unfold derivedFacts cutDerived
    rw [List.filter_map]
    rfl
  rw [hfilter]
  exact queryOf_filter fun pair _ hsame => decide_eq_true (hsame ▸ hkey)

/-- The records that are kept give a key of the list the value that all the
records give it. -/
theorem queryOf_namedFacts_cut (hkey : key ∈ keys) :
    queryOf (namedFacts (cutRecords keys records)) key = queryOf (namedFacts records) key := by
  unfold namedFacts cutRecords
  refine queryOf_flatMap_filter fun record _ hdrop pair hpair hsame => ?_
  have hnot : ¬ (markRecord record.1 ∈ keys ∨
      ∃ field ∈ record.2, markRecordField record.1 field.1 ∈ keys) :=
    fun hsome => hdrop (decide_eq_true hsome)
  rcases List.mem_cons.mp hpair with hmark | hfield
  · refine hnot (.inl ?_)
    have hmarked : markRecord record.1 = key := by rw [← hsame, hmark]
    rw [hmarked]
    exact hkey
  · obtain ⟨field, hmem, rfl⟩ := List.mem_map.mp hfield
    refine hnot (.inr ⟨field, hmem, ?_⟩)
    have hmarked : markRecordField record.1 field.1 = key := hsame
    rw [hmarked]
    exact hkey

/-- **The shorter lists give each key of the list the value that the whole
lists give it.** -/
theorem queryOf_checkedFacts_cut (hkey : key ∈ keys) :
    queryOf (checkedFacts (cutFields keys fields) (cutRecords keys records)
        (cutDerived keys derived)) key =
      queryOf (checkedFacts fields records derived) key := by
  unfold checkedFacts
  rw [queryOf_append, queryOf_append, queryOf_append, queryOf_append,
    queryOf_entityFacts_cut hkey, queryOf_namedFacts_cut hkey, queryOf_derivedFacts_cut hkey]

/-- The names of the shorter lists meet the seven conditions where those of
the whole lists do. -/
theorem wellNamed_cut (hwell : WellNamed actorFields fields records derived) :
    WellNamed actorFields (cutFields keys fields) (cutRecords keys records)
      (cutDerived keys derived) := by
  obtain ⟨hfields, hnames, hdistinct, hactor, hactorFields, hrecordFields, hderived⟩ := hwell
  exact ⟨fun pair hmem => hfields pair (List.mem_filter.mp hmem).1,
    fun entry hmem => hnames entry (List.mem_filter.mp hmem).1,
    List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hdistinct,
    fun entry hmem => hactor entry (List.mem_filter.mp hmem).1,
    hactorFields,
    fun entry hmem => hrecordFields entry (List.mem_filter.mp hmem).1,
    fun pair hmem => hderived pair (List.mem_filter.mp hmem).1⟩

end Cut

namespace Policy

variable {policy : Policy} {query other : Query}

/-- **The rule reads a query only at the keys that the policy names.** -/
theorem allows_congr_keys (hsame : ∀ key ∈ policy.keys, query key = other key) :
    policy.Allows query ↔ policy.Allows other :=
  allows_congr fun pattern hmem =>
    matches_congr fun key hkey => hsame key (List.mem_flatMap.mpr ⟨pattern, hmem, hkey⟩)

/-- Each key of a pattern that a policy excludes is a key that the policy
names. -/
theorem mem_keys_of_mem_exclusions {pattern : Pattern} {pair : Key × Value}
    (hpattern : pattern ∈ policy.exclusions) (hpair : pair ∈ pattern) :
    pair.1 ∈ policy.keys := by
  induction policy with
  | grant permission => exact absurd hpattern (by simp [exclusions])
  | union first second ihFirst ihSecond =>
    rw [keys_union]
    rcases List.mem_append.mp hpattern with hfirst | hsecond
    · exact List.mem_append.mpr (.inl (ihFirst hfirst))
    · exact List.mem_append.mpr (.inr (ihSecond hsecond))
  | excluding base excluded ih =>
    rw [keys_excluding]
    rcases List.mem_append.mp hpattern with hbase | hexcluded
    · exact List.mem_append.mpr (.inl (ih hbase))
    · exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨pattern, hexcluded, List.mem_map.mpr ⟨pair, hpair, rfl⟩⟩))

/--
**What the entity check reads of a query, said more closely.** Two queries
get the same answer from a policy, each asked as the entity check asks it,
where they agree on every key that the policy names and leave each key of an
exclusion out alike. A key that only a grant names is asked for its value
alone.
-/
theorem allows_asked_congr_exclusions
    (hsame : ∀ key ∈ policy.keys, query key = other key)
    (hleft : ∀ pattern ∈ policy.exclusions, ∀ pair ∈ pattern,
      leftOut query pair.1 = leftOut other pair.1) :
    (policy.asked query).Allows query ↔ (policy.asked other).Allows other := by
  induction policy with
  | grant permission =>
    exact Permission.permits_congr_matches fun pattern hmem =>
      matches_congr fun key hkey => hsame key (List.mem_flatMap.mpr ⟨pattern, hmem, hkey⟩)
  | union first second ihFirst ihSecond =>
    rw [keys_union] at hsame
    exact or_congr
      (ihFirst (fun key h => hsame key (List.mem_append.mpr (.inl h)))
        (fun pattern h => hleft pattern (List.mem_append.mpr (.inl h))))
      (ihSecond (fun key h => hsame key (List.mem_append.mpr (.inr h)))
        (fun pattern h => hleft pattern (List.mem_append.mpr (.inr h))))
  | excluding base excluded ih =>
    rw [keys_excluding] at hsame
    refine and_congr
      (ih (fun key h => hsame key (List.mem_append.mpr (.inl h)))
        (fun pattern h => hleft pattern (List.mem_append.mpr (.inl h)))) (not_congr ?_)
    have hpattern : ∀ pattern ∈ excluded, answerable query pattern = answerable other pattern := by
      intro pattern hmem
      unfold answerable
      apply List.filter_congr
      intro pair hpair
      rw [hleft pattern (List.mem_append.mpr (.inr hmem)) pair hpair]
    constructor
    · rintro ⟨asked, hasked, hmatch⟩
      obtain ⟨pattern, hmem, rfl⟩ := List.mem_map.mp hasked
      refine ⟨answerable other pattern, List.mem_map.mpr ⟨pattern, hmem, rfl⟩, ?_⟩
      rw [← hpattern pattern hmem]
      refine (matches_congr fun key hkey => ?_).mp hmatch
      obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hkey
      exact hsame pair.1 (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨pattern, hmem, List.mem_map.mpr ⟨pair, (mem_answerable_iff.mp hpair).1, rfl⟩⟩)))
    · rintro ⟨asked, hasked, hmatch⟩
      obtain ⟨pattern, hmem, rfl⟩ := List.mem_map.mp hasked
      refine ⟨answerable query pattern, List.mem_map.mpr ⟨pattern, hmem, rfl⟩, ?_⟩
      rw [hpattern pattern hmem]
      refine (matches_congr fun key hkey => ?_).mpr hmatch
      obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hkey
      exact hsame pair.1 (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨pattern, hmem, List.mem_map.mpr ⟨pair, (mem_answerable_iff.mp hpair).1, rfl⟩⟩)))

/--
**What the entity check reads of a query.** Two queries get the same answer
from a policy, each asked as the entity check asks it, where they agree on
every key that the policy names and leave each of those keys out alike.
-/
theorem allows_asked_congr
    (hsame : ∀ key ∈ policy.keys, query key = other key)
    (hleft : ∀ key ∈ policy.keys, leftOut query key = leftOut other key) :
    (policy.asked query).Allows query ↔ (policy.asked other).Allows other :=
  allows_asked_congr_exclusions hsame fun _ hpattern pair hpair =>
    hleft pair.1 (mem_keys_of_mem_exclusions hpattern hpair)

variable {message actor entity otherMessage otherActor otherEntity : Query}

/--
**What the entity check reads.** Two requests get the same answer from a
policy where the queries gathered from them agree on every key that the
policy names, and on whether each record that an exclusion names was
passed.
-/
theorem allowsEntity_congr
    (hsame : ∀ key ∈ policy.keys,
      gather message actor entity key = gather otherMessage otherActor otherEntity key)
    (hpassed : ∀ record ∈ policy.excludedRecords,
      (gather message actor entity (markRecord record)).isNone =
        (gather otherMessage otherActor otherEntity (markRecord record)).isNone) :
    policy.AllowsEntity message actor entity ↔
      policy.AllowsEntity otherMessage otherActor otherEntity :=
  allows_asked_congr_exclusions hsame fun _ hpattern pair hpair =>
    leftOut_congr_passed (hsame pair.1 (mem_keys_of_mem_exclusions hpattern hpair))
      fun record hrecord hother =>
        hpassed record (mem_excludedRecords hpattern hpair hrecord hother)

/--
**What the entity check reads of an entity.** For one message and one
actor, two entities get the same answer from a policy where they agree on
each field of a stored record and each derived value that the policy names,
and on whether each record that an exclusion names was passed.
-/
theorem allowsEntity_congr_entity
    (hfields : ∀ key ∈ policy.keys, sourceOf key = .stored ∨ sourceOf key = .derived →
      entity key = otherEntity key)
    (hpassed : ∀ record ∈ policy.excludedRecords,
      (entity (markRecord record)).isNone = (otherEntity (markRecord record)).isNone) :
    policy.AllowsEntity message actor entity ↔ policy.AllowsEntity message actor otherEntity := by
  refine allowsEntity_congr
    (fun key hkey => gather_congr (fun _ => rfl) (fun _ => rfl) (hfields key hkey))
    fun record hrecord => ?_
  rw [gather_of_stored (sourceOf_markRecord record), gather_of_stored (sourceOf_markRecord record)]
  cases actor (markRecord record) with
  | none => exact hpassed record hrecord
  | some _ => rfl

/--
**What the entity check reads of the actor's facts.** For one message and
one entity, two sets of the actor's facts get the same answer from a policy
where they agree on each field of a stored record and each system value that
the policy names, and on whether they state the mark of each record that an
exclusion names.
-/
theorem allowsEntity_congr_actor
    (hfields : ∀ key ∈ policy.keys, sourceOf key = .stored ∨ sourceOf key = .system →
      actor key = otherActor key)
    (hpassed : ∀ record ∈ policy.excludedRecords,
      (actor (markRecord record)).isNone = (otherActor (markRecord record)).isNone) :
    policy.AllowsEntity message actor entity ↔ policy.AllowsEntity message otherActor entity := by
  refine allowsEntity_congr
    (fun key hkey => gather_congr (fun _ => rfl) (hfields key hkey) (fun _ => rfl))
    fun record hrecord => ?_
  rw [gather_of_stored (sourceOf_markRecord record), gather_of_stored (sourceOf_markRecord record)]
  have hsame := hpassed record hrecord
  cases hactor : actor (markRecord record) <;>
    cases hother : otherActor (markRecord record) <;> simp_all

/--
**What the entity check reads of a message.** For one actor and one entity,
two messages get the same answer from a policy where they agree on each key
of a message that the policy names.
-/
theorem allowsEntity_congr_message_keys
    (hkeys : ∀ key ∈ policy.keys, sourceOf key = .message → message key = otherMessage key) :
    policy.AllowsEntity message actor entity ↔ policy.AllowsEntity otherMessage actor entity := by
  refine allowsEntity_congr
    (fun key hkey => gather_congr (hkeys key hkey) (fun _ => rfl) (fun _ => rfl))
    fun record _ => ?_
  rw [gather_of_stored (sourceOf_markRecord record), gather_of_stored (sourceOf_markRecord record)]

/--
**What the check of a message that names no entity reads.** Two requests
get the same answer from a policy where the messages agree on each key of a
message that the policy names, and the actor's facts agree on each field of
a stored record and each system value that it names.
-/
theorem allowsMessage_congr
    (hmessage : ∀ key ∈ policy.keys, sourceOf key = .message → message key = otherMessage key)
    (hactor : ∀ key ∈ policy.keys, sourceOf key = .stored ∨ sourceOf key = .system →
      actor key = otherActor key) :
    policy.AllowsMessage message actor ↔ policy.AllowsMessage otherMessage otherActor :=
  allows_congr_keys fun key hkey =>
    gather_congr (hmessage key hkey) (hactor key hkey) fun _ => rfl

/--
**The keys at which the entity check reads an entity**: each field of a
stored record and each derived value that the policy names, and the mark of
each record that an exclusion names.
-/
def reads (policy : Policy) : List Key :=
  (policy.keys.filter fun key => sourceOf key = .stored ∨ sourceOf key = .derived) ++
    policy.excludedRecords.map markRecord

/-- A field of a stored record, or a derived value, that a policy names is a
key that it reads of an entity. -/
theorem mem_reads_of_mem_keys {key : Key} (hkey : key ∈ policy.keys)
    (hsource : sourceOf key = .stored ∨ sourceOf key = .derived) : key ∈ policy.reads :=
  List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hkey, decide_eq_true hsource⟩))

/-- The mark of a record that an exclusion names is a key that the policy
reads. -/
theorem markRecord_mem_reads {record : String} (hrecord : record ∈ policy.excludedRecords) :
    markRecord record ∈ policy.reads :=
  List.mem_append.mpr (.inr (List.mem_map.mpr ⟨record, hrecord, rfl⟩))

/--
**The entity check reads nothing else of an entity.** An entity that is cut
down to a list of keys gets the answer that the entity gets, where the list
holds each key that the policy reads.
-/
theorem allowsEntity_onlyKeys {keys : List Key} (hkeys : ∀ key ∈ policy.reads, key ∈ keys) :
    policy.AllowsEntity message actor (onlyKeys keys entity) ↔
      policy.AllowsEntity message actor entity :=
  allowsEntity_congr_entity
    (fun _ hkey hsource => onlyKeys_of_mem (hkeys _ (mem_reads_of_mem_keys hkey hsource)))
    fun _ hrecord => by rw [onlyKeys_of_mem (hkeys _ (markRecord_mem_reads hrecord))]

variable {operation : EntityOperation}

/-- An operation with each of its entities cut down to a list of keys. -/
def _root_.SenecaAccess.EntityOperation.onlyKeys (keys : List Key) :
    EntityOperation → EntityOperation
  | .load stored => .load (SenecaAccess.onlyKeys keys stored)
  | .remove stored => .remove (SenecaAccess.onlyKeys keys stored)
  | .create created => .create (SenecaAccess.onlyKeys keys created)
  | .update stored updated =>
    .update (SenecaAccess.onlyKeys keys stored) (SenecaAccess.onlyKeys keys updated)

/-- The entities of an operation: one, or the stored entity and the updated
entity of an update. -/
def _root_.SenecaAccess.EntityOperation.entities : EntityOperation → List Query
  | .load stored => [stored]
  | .remove stored => [stored]
  | .create created => [created]
  | .update stored updated => [stored, updated]

/-- An operation whose entities are cut down to a list of keys gets the
answer that the operation gets, where the list holds each key that the
policy reads. -/
theorem allowsOperation_onlyKeys {keys : List Key} (hkeys : ∀ key ∈ policy.reads, key ∈ keys) :
    policy.AllowsOperation message actor (operation.onlyKeys keys) ↔
      policy.AllowsOperation message actor operation := by
  cases operation with
  | load stored => exact allowsEntity_onlyKeys hkeys
  | remove stored => exact allowsEntity_onlyKeys hkeys
  | create created => exact allowsEntity_onlyKeys hkeys
  | update stored updated =>
    exact and_congr (allowsEntity_onlyKeys hkeys) (allowsEntity_onlyKeys hkeys)

/--
**A list of entities that are cut down is the list, cut down.** Where each
entity is cut down to a list of keys that holds each key which the policy
reads, the entities that the list shows are those that it shows of the
whole entities, cut down alike.
-/
theorem visible_onlyKeys {keys : List Key} {entities : List Query}
    (hkeys : ∀ key ∈ policy.reads, key ∈ keys) :
    policy.visible message actor (entities.map (onlyKeys keys)) =
      (policy.visible message actor entities).map (onlyKeys keys) := by
  unfold visible
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro entity _
  exact decide_eq_decide.mpr (allowsEntity_onlyKeys hkeys)

section Check

variable {system actorFields fields derived : List (String × Value)}
variable {records : List (String × List (String × Value))}

/--
**The plain check of one policy, and an entity that is cut down.** Where
the names that the check is passed meet its conditions, its answer is that
of the entity check on the entity cut down to a list of keys, where the
list holds each key that the policy reads.
-/
theorem check_eq_onlyKeys {keys : List Key}
    (hwell : WellNamed actorFields fields records derived)
    (hkeys : ∀ key ∈ policy.reads, key ∈ keys) :
    policy.check message system actorFields fields records derived =
      .ok (decide (policy.AllowsEntity message (queryOf (requestFacts system actorFields))
        (onlyKeys keys (queryOf (checkedFacts fields records derived))))) := by
  rw [check_of_wellNamed hwell]
  exact congrArg Except.ok (decide_eq_decide.mpr (allowsEntity_onlyKeys hkeys).symm)

/--
**The plain check of one policy, passed shorter lists.** The check gives
one answer of the whole lists and of the lists cut down to a list of keys,
where the names of the whole lists meet its conditions and the list holds
each key that the policy reads. The lists cut down are the fields of the
entity and the derived values whose keys the list holds, and each record of
which the list holds the mark or the key of a field.
-/
theorem check_cut {keys : List Key}
    (hwell : WellNamed actorFields fields records derived)
    (hkeys : ∀ key ∈ policy.reads, key ∈ keys) :
    policy.check message system actorFields (cutFields keys fields) (cutRecords keys records)
        (cutDerived keys derived) =
      policy.check message system actorFields fields records derived := by
  rw [check_of_wellNamed hwell, check_of_wellNamed (wellNamed_cut hwell)]
  refine congrArg Except.ok (decide_eq_decide.mpr (allowsEntity_congr_entity ?_ ?_))
  · intro key hkey hsource
    exact queryOf_checkedFacts_cut (hkeys key (mem_reads_of_mem_keys hkey hsource))
  · intro record hrecord
    rw [queryOf_checkedFacts_cut (hkeys _ (markRecord_mem_reads hrecord))]

end Check

end Policy

end SenecaAccess
