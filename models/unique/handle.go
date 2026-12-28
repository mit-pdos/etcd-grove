// Copyright 2024 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package unique: a MODEL of go1.27.3's `unique` (models/README.md). The type Handle, Value and the documentation
// are Go's; Make keeps its canonical values in one mutex-protected map from the boxed value to its canonical
// pointer, instead of a weak-pointer hash-trie map per type.
//
// Why it behaves as Go's: a value of type T is boxed as a box[T], so two keys of the map[any]any are equal exactly if
// their types T are identical and their values are ==, which is Go's rule (a map per type, compared with the type's
// ==); so two handles of a type are equal exactly if the values they were made of are. (Boxing the value itself would
// not do: any(any(1)) == any(1), so Make[any](1) and Make[int](1) would share an entry.) A NaN equals nothing, in
// both. Go returns the address of one variable for a zero-size type, whose values are all equal: the model's one entry.
//
// Limits: where a program can see a difference (measured: notes/axiom-review/unique-model.md). Go's entries are weak,
// dropped once no handle refers to them, and Go clones the strings of a value; the model's entries are permanent and
// keep the value as given. So the model is claimed only for a type T
//   - whose == is identity: Make(0.0), dropped and collected, then Make(-0.0).Value() is -0 in Go and 0 here;
//   - that holds no pointer the program watches: a cleanup, finalizer or weak pointer on it fires in Go, never here;
//   - whose strings are not made by unsafe from memory that changes: Go's handle keeps the value.
//
// net/netip's addrDetail{isV6 bool; zoneV6 string}, the only type a verified program makes a handle of, is such a type.
// A second type needs a new review of this model.
package unique

import "sync"

// Handle is a globally unique identity for some value of type T.
//
// Two handles compare equal exactly if the two values used to create the handles
// would have also compared equal. The comparison of two handles is trivial and
// typically much more efficient than comparing the values used to create them.
type Handle[T comparable] struct {
	value *T
}

// Value returns a shallow copy of the T value that produced the Handle.
// Value is safe for concurrent use by multiple goroutines.
func (h Handle[T]) Value() T {
	return *h.value
}

// MODEL: the canonical pointers, a *T under the box[T] of each value of type T that was made a handle of.
var (
	handlesMu sync.Mutex
	handles   = make(map[any]any)
)

// box makes the type T part of the key, also if T is an interface type.
type box[T comparable] struct {
	v T
}

// Make returns a globally unique handle for a value of type T. Handles
// are equal if and only if the values used to produce them are equal.
// Make is safe for concurrent use by multiple goroutines.
func Make[T comparable](value T) Handle[T] {
	// MODEL
	handlesMu.Lock()
	defer handlesMu.Unlock() // released too if value has no hash (an interface holding a slice): the lookup panics
	p, ok := handles[box[T]{value}]
	if !ok {
		c := new(T)
		*c = value
		p = c
		handles[box[T]{value}] = p
	}
	return Handle[T]{p.(*T)}
}
