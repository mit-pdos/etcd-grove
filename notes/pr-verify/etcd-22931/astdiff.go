// Prints the functions whose bodies or signatures differ between two Go files.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/parser"
	"go/printer"
	"go/token"
	"os"
)

func funcs(path string) map[string]string {
	fs := token.NewFileSet()
	f, err := parser.ParseFile(fs, path, nil, 0) // no comments
	if err != nil {
		panic(err)
	}
	m := map[string]string{}
	for _, d := range f.Decls {
		fd, ok := d.(*ast.FuncDecl)
		if !ok {
			continue
		}
		name := fd.Name.Name
		if fd.Recv != nil {
			var b bytes.Buffer
			printer.Fprint(&b, fs, fd.Recv.List[0].Type)
			name = b.String() + "." + name
		}
		var b bytes.Buffer
		printer.Fprint(&b, token.NewFileSet(), fd)
		m[name] = b.String()
	}
	return m
}

func main() {
	a, b := funcs(os.Args[1]), funcs(os.Args[2])
	for n, s := range a {
		if t, ok := b[n]; !ok {
			fmt.Println("removed", n)
		} else if s != t {
			fmt.Println("changed", n)
		}
	}
	for n := range b {
		if _, ok := a[n]; !ok {
			fmt.Println("added", n)
		}
	}
}
