#!/bin/sh
# The relations of public-data/points-to-doop.kl1, taken from the facts Doop generates
# (public-data/README.md, *Points-to facts from Doop*): selected columns of Doop's .facts
# files, which are tab-separated already, written as the tables the program declares.
# A backslash in a value is doubled, as a string cell of a table file writes it.
#
#   sh public-data/doop-to-tsv.sh <Doop's database directory> <output directory>
set -eu
db=$1
out=$2
mkdir -p "$out"

# pick <facts file> <output file> <column>... : those columns of every row, in that order.
pick() {
    file=$1; target=$2; shift 2
    awk -F'\t' -v OFS='\t' -v cols="$*" '
        BEGIN { n = split(cols, c, " ") }
        {
            line = ""
            for (i = 1; i <= n; i++) {
                v = $(c[i]); gsub(/\\/, "\\\\", v)
                line = (i == 1) ? v : line OFS v
            }
            print line
        }' "$db/$file.facts" > "$out/$target.tsv"
    echo "$target: $(wc -l < "$out/$target.tsv" | tr -d ' ') rows"
}

# Doop's schema (souffle-logic/facts): AssignHeapAllocation(insn, index, heap, to, method),
# AssignLocal and AssignCast(insn, index, from, to, ...), LoadInstanceField(insn, index, to,
# base, field, method), StoreInstanceField(insn, index, from, base, field, method),
# LoadStaticField(insn, index, to, field, method), StoreStaticField(insn, index, from, field,
# method), Static-, Special- and VirtualMethodInvocation(insn, index, signature, [base,]
# method), ActualParam(index, invocation, var), FormalParam(index, method, var),
# ThisVar(method, var), Return(insn, index, var, method), AssignReturnValue(invocation, var),
# Method(method, name, params, type, return type, descriptor, arity), NormalHeap(heap, type),
# DirectSuperclass(type, superclass).
pick AssignHeapAllocation alloc 4 3
pick AssignLocal assign 4 3
pick AssignCast cast 4 3
pick LoadInstanceField load 3 4 5
pick StoreInstanceField store 4 5 3
pick LoadStaticField static_load 3 4
pick StoreStaticField static_store 4 3
pick StaticMethodInvocation static_call 1 3
pick SpecialMethodInvocation special_call 1 3 4
pick VirtualMethodInvocation virtual_call 1 4 3
pick ActualParam actual 2 1 3
pick FormalParam formal 2 1 3
pick ThisVar this_var 1 2
pick Return return 4 3
pick AssignReturnValue return_to 1 2
pick Method method 1 2 6 4
pick NormalHeap heap_type 1 2
pick DirectSuperclass superclass 1 2
