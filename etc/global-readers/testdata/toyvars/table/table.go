// Package table has the variables of TestVarsOf.
package table

var T = [3]int{1, 2, 3}
var U = T[1:]
var tab map[int]int

func init() { tab = map[int]int{T[0]: 1} }

func Get(i int) int     { return T[i] }
func Slice() []int      { return U }
func Lookup(i int) int  { return tab[i] }
func Double(i int) int  { return 2 * i }
func Fn() func(int) int { return Lookup }
