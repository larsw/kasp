% Non-3-colorability by saturation (Eiter and Gottlob): the program has an answer set exactly
% when the graph has no 3-coloring. The disjunctive heads form a head cycle through w, so the
% solver checks every candidate for minimality with a nested SAT call.
#const k = 7.
rim(1..k).
node(0). node(X) :- rim(X).
edge(0,X) :- rim(X).
edge(X,X+1) :- rim(X), X < k.
edge(k,1).
col(X,r) | col(X,g) | col(X,b) :- node(X).
w :- edge(X,Y), col(X,C), col(Y,C).
col(X,r) :- w, node(X).
col(X,g) :- w, node(X).
col(X,b) :- w, node(X).
:- not w.
#show w/0.
