/**
 * Tree-sitter starter grammar for glean 0.8.0.
 * Mirrors the exact surface syntax declared in src/glean/speak.lean.
 */
module.exports = grammar({
  name: 'glean',

  extras: $ => [
    /\s/,
    $.line_comment,
    $.block_comment,
  ],

  word: $ => $.identifier,

  rules: {
    source_file: $ => repeat($._item),

    _item: $ => choice(
      $.import_decl,
      $.open_decl,
      $.world_decl,
      $.law_decl,
      $.part_decl,
      $.main_decl,
    ),

    import_decl: $ => seq('import', $.module_path),
    open_decl: $ => seq('open', $.module_path),
    module_path: $ => seq($.identifier, repeat(seq('.', $.identifier))),

    world_decl: $ => seq(
      'world',
      field('name', $.identifier),
      optional(field('modifier', choice('closed', 'nested'))),
      'where',
      'registers',
      repeat($.register_decl),
      optional(seq('fns', repeat($.fn_decl))),
      optional(seq('tables', repeat($.table_decl))),
      optional(seq('looks', repeat($.look_decl))),
    ),

    register_decl: $ => seq(
      field('name', $.identifier),
      '[',
      optional(commaSep1($.index_bound)),
      ']',
      ':',
      field('type', $.register_type),
      optional(seq('is', $.string)),
      optional('lent'),
      optional($.clock_spec),
    ),

    index_bound: $ => seq($.identifier, optional(seq('<', $.expression))),

    register_type: $ => choice(
      $.machine_type,
      seq(optional('-'), $.number, '..<', $.number, optional(seq('as', $.machine_type))),
    ),

    machine_type: $ => choice('i8', 'i16', 'i32', 'i64', 'u8', 'u16', 'u32', 'u64'),

    clock_spec: $ => seq('struck', 'at', $.expression, 'from', optional('-'), $.number),

    fn_decl: $ => seq(
      field('name', $.identifier),
      '(',
      optional(commaSep1($.identifier)),
      ')',
      '=',
      field('body', $.expression),
    ),

    table_decl: $ => seq(
      field('name', $.identifier),
      '(',
      optional(commaSep1($.identifier)),
      ')',
      'is',
      $.string,
      optional(seq('all', $.string)),
    ),

    look_decl: $ => seq(
      field('name', $.identifier),
      '(',
      optional(commaSep1($.identifier)),
      ')',
      'is',
      $.string,
      optional(seq('of', commaSep1($.identifier))),
      'makes',
      commaSep1($.identifier),
    ),

    law_decl: $ => seq(
      'law',
      field('name', $.identifier),
      optional(seq('(', optional(commaSep1($.identifier)), ')')),
      'of',
      field('world', $.identifier),
      optional($.string),
      field('body', $.block),
    ),

    part_decl: $ => seq(
      'part',
      field('name', $.identifier),
      'of',
      field('world', $.identifier),
      field('body', $.block),
    ),

    main_decl: $ => seq(
      'def',
      'main',
      ':',
      'IO',
      'Unit',
      ':=',
      'speak',
      $.string,
      $.identifier,
      '[',
      optional(commaSep1($.module_path)),
      ']',
    ),

    block: $ => seq('{', repeat($.statement), '}'),

    statement: $ => choice(
      $.block,
      $.update_stmt,
      $.turn_stmt,
      $.swap_stmt,
      $.trade_stmt,
      $.when_stmt,
      $.let_stmt,
      $.each_stmt,
      $.once_stmt,
      $.with_stmt,
      $.rungs_stmt,
      $.borrow_stmt,
      $.do_stmt,
      $.undo_stmt,
    ),

    place: $ => seq($.identifier, '[', commaSep1($.expression), ']'),

    update_stmt: $ => seq($.place, choice('+=', '-=', '^='), $.expression),
    turn_stmt: $ => seq('turn', $.place),
    swap_stmt: $ => seq($.place, '<->', $.place),
    trade_stmt: $ => seq('trade', $.place, 'by', $.expression, ',', $.place, 'by', $.expression),
    when_stmt: $ => seq('when', $.expression, $.statement),
    let_stmt: $ => seq('let', $.identifier, '=', $.expression),
    each_stmt: $ => seq('each', $.identifier, '<', $.expression, $.statement),
    once_stmt: $ => seq('once', $.place, 'when', $.expression, $.statement),
    with_stmt: $ => seq('with', $.identifier, '(', optional(commaSep1($.expression)), ')', $.statement),
    rungs_stmt: $ => seq('rungs', $.identifier, 'of', $.expression, $.statement),
    borrow_stmt: $ => seq('borrow', $.identifier, '[', $.number, ']', $.statement),
    do_stmt: $ => seq('do', $.identifier, optional(seq('where', commaSep1($.rename_pair)))),
    undo_stmt: $ => seq('undo', $.identifier, optional(seq('where', commaSep1($.rename_pair)))),
    rename_pair: $ => seq($.identifier, '=', $.identifier),

    expression: $ => choice(
      $.ternary_expression,
      $.binary_expression,
      $.unary_expression,
      $.call_expression,
      $.place,
      $.parenthesized_expression,
      $.number,
      $.identifier,
    ),

    ternary_expression: $ => prec.right(1, seq($.expression, '?', $.expression, ':', $.expression)),

    binary_expression: $ => choice(
      ...[
        ['||', 2],
        ['&&', 3],
        ['|', 4],
        ['^', 5],
        ['&', 6],
        ['==', 7], ['!=', 7], ['<', 7], ['<=', 7], ['>', 7], ['>=', 7],
        ['<<', 8], ['>>', 8],
        ['+', 9], ['-', 9],
        ['*', 10], ['/', 10], ['%', 10],
      ].map(([op, p]) => prec.left(p, seq($.expression, op, $.expression)))
    ),

    unary_expression: $ => prec(11, seq(choice('-', '!', '~'), $.expression)),

    call_expression: $ => prec(12, seq($.identifier, '(', optional(commaSep1($.expression)), ')')),
    parenthesized_expression: $ => seq('(', $.expression, ')'),

    identifier: $ => /[A-Za-z_][A-Za-z0-9_]*/,
    number: $ => /0[xX][0-9a-fA-F]+|0[bB][01]+|[0-9]+/,
    string: $ => /"([^"\\]|\\.)*"/,
    line_comment: $ => /--[^\n]*/,
    block_comment: $ => token(seq('/-', /([^-]|-+[^-/])*/, '-/')),
  },
});

function commaSep1(rule) {
  return seq(rule, repeat(seq(',', rule)));
}
