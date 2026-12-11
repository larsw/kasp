% Minimum vertex cover of the pseudo-random graph of coloring.lp, optimized with #minimize.
#const n = 40.
node(1..n).
edge(X,Y) :- node(X), node(Y), X < Y, (X * 7919 + Y * 104729) \ 100 < 5.
{ cover(X) } :- node(X).
:- edge(X,Y), not cover(X), not cover(Y).
#minimize { 1,X : cover(X) }.
#show cover/1.
